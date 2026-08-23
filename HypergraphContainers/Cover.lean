/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Algorithm
import HypergraphContainers.Defs

/-!
# The cover hypergraph container lemma

This file proves the *cover* hypergraph container lemma of Marcelo Campos and Wojciech Samotij,
*Towards an optimal hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)):
the independent sets of an `r`-uniform hypergraph `H` on a finite vertex set `V` admit a container
family whose fingerprints are small and whose containers `C` are almost independent, in the sense
that `H[C]` has a small `p`-cover.

## Main results

* `Hypergraph.exists_containers_cover` is the container lemma for hypergraphs (Theorem A).

It is obtained from `HypergraphContainers.exists_containers_finset`, the same statement for finite
families of finite sets, by transferring the finite vertex set of `H` to a `Finset` and
transporting the resulting container family along `HypergraphContainers.ContainerFamily.comap`.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

open scoped Hypergraph

namespace Hypergraph

variable {α : Type*}

/-- A small cover of a finite family transfers to a small cover of the induced subhypergraph. -/
private lemma hasSmallCover_induce {H : Hypergraph α} {𝓗₀ : Finset (Finset α)} {C : Finset α}
    {p : ℝ} (hmem : ∀ E : Finset α, E ∈ 𝓗₀ ↔ (E : Set α) ∈ E(H))
    (h : HypergraphContainers.HasSmallCover p 𝓗₀ C) :
    (H.induce (C : Set α)).HasSmallCover p := by
  classical
  obtain ⟨𝓖, h𝓖sub, h𝓖two, h𝓖cov, h𝓖wt⟩ := h
  refine ⟨ofFinset C 𝓖 h𝓖sub, rfl, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨E, hE, rfl⟩ := mem_edgeSet_ofFinset.1 he
    rw [Set.ncard_coe_finset]
    exact h𝓖two E hE
  · rintro e ⟨heH, heC⟩
    have hcoe : (({v ∈ C | v ∈ e} : Finset α) : Set α) = e := by
      ext x
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨And.right, fun hx ↦ ⟨heC hx, hx⟩⟩
    obtain ⟨E, hE, hEF⟩ := h𝓖cov _ ((hmem _).2 (by rw [hcoe]; exact heH))
      (by rw [← Finset.coe_subset, hcoe]; exact heC)
    exact ⟨(E : Set α), mem_edgeSet_ofFinset.2 ⟨E, hE, rfl⟩, by rw [← hcoe]; exact_mod_cast hEF⟩
  · rw [weight_ofFinset]
    exact (Set.ncard_coe_finset C).symm ▸ h𝓖wt

/-- **The cover hypergraph container lemma** (Theorem A).

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`. For every `p ∈ (0, 1/(8r²)]`
the independent sets of `H` admit a container family such that:

* every fingerprint is a set of at most `8r²p|V|` vertices of `H`;
* every container `C` is a set of vertices of `H` for which `H[C]` has a small `p`-cover, i.e. is
  covered by a hypergraph on `C` of `p`-weight at most `p|C|` all of whose edges have at least two
  vertices.

Unfolding `Hypergraph.ContainerFamily`, the first item is `g I ⊆ I` for every independent set `I`
and the second is `I ⊆ f (g I)`, for the fingerprint map `g` and container map `f` of the family;
see `Combinatorics.Hypergraph.exists_containers_cover'` for the statement spelled out. -/
theorem exists_containers_cover {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : H.IsUniform r) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ 𝒞 : H.ContainerFamily,
      𝒞.FingerprintsSatisfy (fun S ↦ S ⊆ V(H) ∧ (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard) ∧
      𝒞.ContainersSatisfy (fun C ↦ C ⊆ V(H) ∧ (H.induce C).HasSmallCover p) := by
  classical
  set V : Finset α := hV.toFinset with hVdef
  have hVcoe : (V : Set α) = V(H) := hV.coe_toFinset
  set toF : Set α → Finset α := fun s ↦ {v ∈ V | v ∈ s} with htoFdef
  have htoF : ∀ s ⊆ V(H), ((toF s : Finset α) : Set α) = s := by
    intro s hs
    ext x
    simp only [htoFdef, Finset.coe_filter, Set.mem_setOf_eq, ← Finset.mem_coe, hVcoe]
    exact ⟨And.right, fun hx ↦ ⟨hs hx, hx⟩⟩
  have htoFfin : ∀ K : Finset α, K ⊆ V → toF (K : Set α) = K := by
    intro K hK
    ext x
    simp only [htoFdef, Finset.mem_filter, Finset.mem_coe]
    exact ⟨And.right, fun hx ↦ ⟨hK hx, hx⟩⟩
  set 𝓗₀ : Finset (Finset α) := {E ∈ V.powerset | (E : Set α) ∈ E(H)} with h𝓗₀def
  have hmem𝓗₀ : ∀ E : Finset α, E ∈ 𝓗₀ ↔ (E : Set α) ∈ E(H) := by
    intro E
    rw [h𝓗₀def, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨And.right, fun hE ↦ ⟨fun x hx ↦ ?_, hE⟩⟩
    rw [← Finset.mem_coe, hVcoe]
    exact subset_vertexSet_of_mem_edgeSet hE hx
  obtain ⟨𝒟, hfing, hcont⟩ :=
    HypergraphContainers.exists_containers_finset (V := V) (𝓗₀ := 𝓗₀)
      (fun E hE ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1)
      (fun E hE ↦ by rw [← Set.ncard_coe_finset]; exact hH _ ((hmem𝓗₀ E).1 hE)) hp₀ hp
  have hindep : ∀ I ∈ H.indepSets, toF I ∈ HypergraphContainers.indepFinsets V 𝓗₀ := by
    refine fun I hI ↦ ⟨Finset.filter_subset .., fun E hE hEI ↦ hI.2 _ ((hmem𝓗₀ E).1 hE) ?_⟩
    rw [← htoF I hI.1]
    exact_mod_cast hEI
  refine ⟨𝒟.comap (φ := toF) (fun _ _ h ↦ Finset.coe_subset.2 h) hindep (fun I hI ↦ htoF I hI.1)
    (fun S hS ↦ htoFfin S (hfing S hS).1), ?_, ?_⟩
  · refine HypergraphContainers.ContainerFamily.comap_fingerprintsSatisfy fun S hS ↦ ?_
    obtain ⟨hSV, hScard⟩ := hfing S hS
    refine ⟨by rw [← hVcoe]; exact_mod_cast hSV, ?_⟩
    rw [Set.ncard_coe_finset, ← hVcoe, Set.ncard_coe_finset]
    exact hScard
  · refine HypergraphContainers.ContainerFamily.comap_containersSatisfy fun C hC ↦ ?_
    obtain ⟨hCV, hcov⟩ := hcont C hC
    exact ⟨by rw [← hVcoe]; exact_mod_cast hCV, hasSmallCover_induce hmem𝓗₀ hcov⟩

end Hypergraph
