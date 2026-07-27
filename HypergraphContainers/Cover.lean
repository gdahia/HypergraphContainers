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
([arXiv:2408.06617](https://arxiv.org/abs/2408.06617)): the independent sets of an `r`-uniform
hypergraph `H` on a finite vertex set `V` can be described by a family `𝒮` of *fingerprints*
together with maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that `g I ⊆ I ⊆ f (g I)` for every
independent set `I`, each fingerprint is small, and each *container* `C = f S` carries a
hypergraph of small `p`-weight, with all edges of size at least two, that covers `H[C]`.

## Main results

* `Hypergraph.exists_containers_cover` is the container lemma for hypergraphs (Theorem A).

It is obtained from `HypergraphContainers.exists_containers_finset`, the same statement for finite
families of finite sets, by transferring the finite vertex set of `H` to a `Finset`.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*][CamSam24]
-/

open scoped Hypergraph

namespace Hypergraph

/-- **The cover hypergraph container lemma** (Theorem A).

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`. For every `p ∈ (0, 1/(8r²)]`
there are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `8r²p|V|` elements;
* for every `S ∈ 𝒮`, the container `C = f S` carries a hypergraph `G` with `w_p(G) ≤ p|C|` that
  covers `H[C]` and all of whose edges have at least two vertices.

The condition that the edges of `G` have at least two vertices is what makes the last item
non-trivial: every hypergraph on `C` is covered by the hypergraph of singletons, whose `p`-weight
is exactly `p|C|`. -/
theorem exists_containers_cover {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : H.IsUniform r) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ G.weight p ≤ p * (f S).ncard := by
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
    exact Hypergraph.subset_vertexSet_of_mem_edgeSet hE hx
  obtain ⟨𝒮f, gf, ff, hmain, hfing⟩ :=
    HypergraphContainers.exists_containers_finset (V := V) (𝓗₀ := 𝓗₀)
      (fun E hE ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1)
      (fun E hE ↦ by rw [← Set.ncard_coe_finset]; exact hH _ ((hmem𝓗₀ E).1 hE)) hp₀ hp
  have hindep : ∀ I ∈ H.indepSets, toF I ⊆ V ∧ ∀ E ∈ 𝓗₀, ¬ E ⊆ toF I := by
    intro I hI
    refine ⟨Finset.filter_subset .., fun E hE hEI ↦ hI.2 _ ((hmem𝓗₀ E).1 hE) ?_⟩
    rw [← htoF I hI.1]
    exact_mod_cast hEI
  refine ⟨(fun S : Finset α ↦ (S : Set α)) '' (𝒮f : Set (Finset α)),
    fun I ↦ ((gf (toF I) : Finset α) : Set α), fun S ↦ ((ff (toF S) : Finset α) : Set α),
    fun I hI ↦ ?_, ?_⟩
  · dsimp only
    obtain ⟨hmem, hsub, hsup⟩ := hmain (toF I) (hindep I hI).1 (hindep I hI).2
    refine ⟨⟨gf (toF I), hmem, rfl⟩, ?_, ?_⟩
    · exact (Finset.coe_subset.2 hsub).trans (htoF I hI.1).subset
    · rw [htoFfin _ (hfing _ hmem).1]
      exact (htoF I hI.1).symm.subset.trans (Finset.coe_subset.2 hsup)
  · rintro S ⟨Sf, hSf, rfl⟩
    dsimp only
    obtain ⟨hSV, hfV, hcard, 𝓖, h𝓖sub, h𝓖two, h𝓖cov, h𝓖wt⟩ := hfing Sf hSf
    rw [htoFfin Sf hSV]
    have hcoeff : ((ff Sf : Finset α) : Set α) ⊆ V(H) := by
      rw [← hVcoe]
      exact_mod_cast hfV
    refine ⟨by rw [← hVcoe]; exact_mod_cast hSV, hcoeff, ?_, ?_⟩
    · rw [Set.ncard_coe_finset, ← hVcoe, Set.ncard_coe_finset]
      exact hcard
    · refine ⟨⟨((ff Sf : Finset α) : Set α), ((𝓖.image (fun E : Finset α ↦ (E : Set α))) :
        Set (Set α)), fun e he ↦ ?_⟩, rfl, fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
      · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 he
        exact_mod_cast h𝓖sub E hE
      · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 he
        rw [Set.ncard_coe_finset]
        exact h𝓖two E hE
      · obtain ⟨E, hE, hEe⟩ := h𝓖cov (toF e) ((hmem𝓗₀ _).2 (by
          rw [htoF e (Hypergraph.subset_vertexSet_of_mem_edgeSet he.1)]
          exact he.1)) (by
            rw [← Finset.coe_subset, htoF e (Hypergraph.subset_vertexSet_of_mem_edgeSet he.1)]
            exact he.2)
        refine ⟨(E : Set α), Finset.mem_coe.2 (Finset.mem_image_of_mem _ hE), ?_⟩
        rw [← htoF e (Hypergraph.subset_vertexSet_of_mem_edgeSet he.1)]
        exact_mod_cast hEe
      · rw [Hypergraph.weight, Set.ncard_coe_finset]
        refine le_trans (le_of_eq ?_) h𝓖wt
        rw [finsum_mem_coe_finset, Finset.sum_image fun x _ y _ hxy ↦ Finset.coe_injective hxy,
          HypergraphContainers.wt]
        exact Finset.sum_congr rfl fun E _ ↦ by rw [Set.ncard_coe_finset]

end Hypergraph
