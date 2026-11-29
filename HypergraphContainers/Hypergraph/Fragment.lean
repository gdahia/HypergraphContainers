/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic

/-!
# Minimal fragments

Let `H` be a hypergraph and let `W` be a set. Park and Pham, *A proof of the Kahn–Kalai conjecture*,
J. Amer. Math. Soc. 37 (2024), Section 2.1, define the minimum `(S, W)`-fragment `T(S, W)` as a set
of smallest size of the form `S' \ W` with `S'` an edge and `S' ⊆ W ∪ S`. This file works with the
minimal fragments of `H` with respect to `W`: the minimal edges of `∂*_W H`, that is, the
inclusion-minimal sets `e \ W` with `e ∈ E(H)`. Every minimum `(S, W)`-fragment is a minimal
fragment, and every edge of `H` contains a minimal fragment.

A minimal fragment `T` is contained in every edge `e ⊆ W ∪ T` of `H`. Hence a subset `F` of a
minimal fragment `e \ W` is determined by `W ∪ F` and `e \ F`.

## Main definitions

* `Hypergraph.minimalFragments H W`: the hypergraph of the minimal fragments of `H` with respect to
  `W`, on the vertex set `V(H) \ W`.

## Main statements

* `Hypergraph.exists_mem_minimalFragments_subset`: every edge of `H` contains a minimal fragment.
* `Hypergraph.sep_eq_of_subset_sdiff_mem_minimalFragments`: a subset `F` of a minimal fragment
  `e \ W` consists of the vertices of `W ∪ F` outside `e \ F` that lie in every edge of `H` inside
  `W ∪ F ∪ e \ F`.
-/

@[expose] public section

open Set

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {e F T W : Set α}

variable (H W) in
/-- The minimal fragments of `H` with respect to `W`: the minimal edges of `∂*_W H`, that is, the
inclusion-minimal sets `e \ W` with `e ∈ E(H)`. Their vertex set is `V(H) \ W`. -/
def minimalFragments : Hypergraph α :=
  (H.sdiff W).minimal

lemma exists_mem_sdiff_eq_of_mem_minimalFragments (hT : T ∈ E(H.minimalFragments W)) :
    ∃ e ∈ E(H), e \ W = T :=
  hT.prop

lemma disjoint_of_mem_minimalFragments (hT : T ∈ E(H.minimalFragments W)) : Disjoint T W := by
  obtain ⟨e, -, rfl⟩ := hT.prop
  exact disjoint_sdiff_left

/-- A minimal fragment `T` with respect to `W` is contained in every edge `e ⊆ W ∪ T` of `H`. -/
lemma subset_of_mem_minimalFragments (hT : T ∈ E(H.minimalFragments W)) (he : e ∈ E(H))
    (heWT : e ⊆ W ∪ T) : T ⊆ e :=
  (hT.le_of_le ⟨e, he, rfl⟩ (sdiff_subset_iff.2 heWT)).trans sdiff_subset

/-- If `H` has finitely many edges, then every edge of `H` contains a minimal fragment with respect
to `W`. -/
lemma exists_mem_minimalFragments_subset (hE : E(H).Finite) (he : e ∈ E(H)) (W : Set α) :
    ∃ T ∈ E(H.minimalFragments W), T ⊆ e := by
  obtain ⟨T, hT, hTe⟩ :=
    exists_mem_minimal_subset (H := H.sdiff W) (hE.image (· \ W)) ⟨e, he, rfl⟩
  exact ⟨T, hT, hTe.trans sdiff_subset⟩

/-- A subset `F` of a minimal fragment `e \ W` of `H` is determined by `W ∪ F` and `e \ F`: it
consists of the vertices of `W ∪ F` outside `e \ F` that lie in every edge of `H` contained in
`W ∪ F ∪ e \ F`. -/
lemma sep_eq_of_subset_sdiff_mem_minimalFragments (he : e ∈ E(H))
    (hT : e \ W ∈ E(H.minimalFragments W)) (hF : F ⊆ e \ W) :
    {x ∈ W ∪ F | x ∉ e \ F ∧ ∀ f ∈ E(H), f ⊆ W ∪ F ∪ e \ F → x ∈ f} = F := by
  have hFe : F ⊆ e := hF.trans sdiff_subset
  ext x
  constructor
  · rintro ⟨-, hxe, hx⟩
    by_contra hxF
    exact hxe ⟨hx e he (by grind), hxF⟩
  · intro hx
    refine ⟨.inr hx, fun h ↦ h.2 hx, ?_⟩
    intro f hf hfe
    exact subset_of_mem_minimalFragments hT hf (by grind) (hF hx)

end Hypergraph
