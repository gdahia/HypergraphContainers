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
the independent sets of an `r`-uniform
hypergraph `H` on a finite vertex set `V` can be described by a family `𝒮` of *fingerprints*
together with maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that `g I ⊆ I ⊆ f (g I)` for every
independent set `I`, each fingerprint is small, and each *container* `C = f S` carries a
hypergraph of small `p`-weight, with all edges of size at least two, that covers `H[C]`.

## Main results

* `Hypergraph.exists_containers_cover` is the container lemma for hypergraphs (Theorem A).

It is obtained from `HypergraphContainers.exists_containers_finset`, the same statement for finite
families of finite sets, by transferring the finite vertex set of `H` to a `Finset`.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

open scoped Hypergraph

namespace Hypergraph

private theorem exists_containers_cover_raw {α : Type*} {H : Hypergraph α}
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
    constructor
    · exact And.right
    · intro hE
      refine ⟨?_, hE⟩
      intro x hx
      rw [← Finset.mem_coe, hVcoe]
      exact Hypergraph.subset_vertexSet_of_mem_edgeSet hE hx
  have h𝓗₀unif : ∀ E ∈ 𝓗₀, E.card = r := by
    intro E hE
    rw [← Set.ncard_coe_finset]
    exact hH _ ((hmem𝓗₀ E).1 hE)
  obtain ⟨𝒮f, gf, ff, hmain, hfing⟩ :=
    HypergraphContainers.exists_containers_finset (V := V) (𝓗₀ := 𝓗₀)
      (fun E hE ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1)
      h𝓗₀unif hp₀ hp
  have hindep : ∀ I ∈ H.indepSets, toF I ⊆ V ∧ ∀ E ∈ 𝓗₀, ¬ E ⊆ toF I := by
    intro I hI
    refine ⟨Finset.filter_subset .., ?_⟩
    intro E hE hEI
    apply hI.2 _ ((hmem𝓗₀ E).1 hE)
    rw [← htoF I hI.1]
    exact_mod_cast hEI
  refine ⟨(fun S : Finset α ↦ (S : Set α)) '' (𝒮f : Set (Finset α)),
    fun I ↦ ((gf (toF I) : Finset α) : Set α), fun S ↦ ((ff (toF S) : Finset α) : Set α),
    ?_, ?_⟩
  · intro I hI
    dsimp only
    obtain ⟨hmem, hsub, hsup⟩ := hmain (toF I) (hindep I hI).1 (hindep I hI).2
    refine ⟨⟨gf (toF I), hmem, rfl⟩, ?_, ?_⟩
    · exact (Finset.coe_subset.2 hsub).trans (htoF I hI.1).subset
    · rw [htoFfin _ (hfing _ hmem).1]
      exact (htoF I hI.1).symm.subset.trans (Finset.coe_subset.2 hsup)
  · rintro S ⟨Sf, hSf, rfl⟩
    dsimp only
    obtain ⟨hSV, hfV, hcard, 𝓖, h𝓖sub, h𝓖two, h𝓖cov, h𝓖wt⟩ := hfing Sf hSf
    rw [htoFfin Sf hSV]
    refine ⟨by rw [← hVcoe]; exact_mod_cast hSV, ?_, ?_, ?_⟩
    · rw [← hVcoe]
      exact_mod_cast hfV
    · rw [Set.ncard_coe_finset, ← hVcoe, Set.ncard_coe_finset]
      exact hcard
    · let G := Hypergraph.ofFinset (ff Sf) 𝓖 h𝓖sub
      refine ⟨G, rfl, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨E, hE, rfl⟩ := Hypergraph.mem_edgeSet_ofFinset.1 he
        rw [Set.ncard_coe_finset]
        exact h𝓖two E hE
      · intro e he
        have heV := Hypergraph.subset_vertexSet_of_mem_edgeSet he.1
        rw [← htoF e heV] at he ⊢
        obtain ⟨E, hE, hEe⟩ :=
          h𝓖cov (toF e) ((hmem𝓗₀ _).2 he.1) (Finset.coe_subset.1 he.2)
        refine ⟨(E : Set α), Hypergraph.mem_edgeSet_ofFinset.2 ⟨E, hE, rfl⟩, ?_⟩
        exact_mod_cast hEe
      · change (Hypergraph.ofFinset (ff Sf) 𝓖 h𝓖sub).weight p ≤ p * ((ff Sf : Set α).ncard)
        rw [Hypergraph.weight_ofFinset, Set.ncard_coe_finset]
        exact h𝓖wt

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
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard ∧
      ∃ G : Hypergraph α, V(G) = F.container S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
        G.Covers (H.induce (F.container S)) ∧ G.weight p ≤ p * (F.container S).ncard := by
  obtain ⟨𝒮, g, f, hmain, hrest⟩ := exists_containers_cover_raw hV hH hp₀ hp
  exact ⟨{
    fingerprints := 𝒮
    fingerprint := g
    fingerprint_subset_vertexSet := fun S hS ↦ (hrest S hS).1
    fingerprint_mem := fun I hI ↦ (hmain I hI).1
    fingerprint_subset := fun I hI ↦ (hmain I hI).2.1
    container := f
    container_subset_vertexSet := fun S hS ↦ (hrest S hS).2.1
    subset_container := fun I hI ↦ (hmain I hI).2.2
  }, fun S hS ↦ (hrest S hS).2.2⟩

end Hypergraph
