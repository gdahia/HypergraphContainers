/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
import Mathlib.Data.Set.Finite.Powerset

/-!
# Minimal fragments

Let `H` be a hypergraph and let `W` be a set. Park and Pham, *A proof of the Kahn–Kalai conjecture*,
J. Amer. Math. Soc. 37 (2024), Section 2.1, define the minimum `(S, W)`-fragment `T(S, W)` as a set
of smallest size of the form `S' \ W` with `S'` an edge and `S' ⊆ W ∪ S`. This file works with the
minimal fragments of `H` with respect to `W`: the minimal edges of `∂*_W H`, that is, the
inclusion-minimal sets `e \ W` with `e ∈ E(H)`. Every minimum `(S, W)`-fragment is a minimal
fragment, and every edge of `H` contains a minimal fragment, so the minimal fragments cover `H`.

A minimal fragment `T` is contained in every edge `e ⊆ W ∪ T` of `H`. Hence a set `Z` determines the
minimal fragments `T ⊆ Z` with respect to `Z \ T` up to at most `2 ^ ℓ` choices when the edges of
`H` have at most `ℓ` vertices. This is the counting step in the proof of Lemma 2.1 of Park and
Pham. For the same reason, a subset `F` of a minimal fragment `e \ W` is determined by `W ∪ F` and
`e \ F`.

## Main definitions

* `Hypergraph.minimalFragments H W`: the hypergraph of the minimal fragments of `H` with respect to
  `W`, on the vertex set `V(H) \ W`.

## Main statements

* `Hypergraph.exists_mem_minimalFragments_subset`: every edge of `H` contains a minimal fragment.
* `Hypergraph.covers_sup_restrict_of_covers_restrict`: a cover of the minimal fragments with at most
  `k` vertices, together with the minimal fragments with more than `k` vertices, covers `H`.
* `Hypergraph.IsIndep.isIndep_minimalFragments`: if `W ∪ J` is independent in `H`, then `J \ W` is
  independent in the hypergraph of the minimal fragments with respect to `W`.
* `Hypergraph.ncard_setOf_mem_minimalFragments_sdiff_le`: at most `2 ^ ℓ` sets `T ⊆ Z` are minimal
  fragments with respect to `Z \ T`.
* `Hypergraph.sep_eq_of_subset_sdiff_mem_minimalFragments`: a subset `F` of a minimal fragment
  `e \ W` consists of the vertices of `W ∪ F` outside `e \ F` that lie in every edge of `H` inside
  `W ∪ F ∪ e \ F`.
-/

@[expose] public section

open Set

namespace Hypergraph

variable {α : Type*} {G H : Hypergraph α} {e F J T W Z : Set α}

variable (H W) in
/-- The minimal fragments of `H` with respect to `W`: the minimal edges of `∂*_W H`, that is, the
inclusion-minimal sets `e \ W` with `e ∈ E(H)`. Their vertex set is `V(H) \ W`. -/
def minimalFragments : Hypergraph α :=
  (H.sdiff W).minimal

@[simp]
lemma vertexSet_minimalFragments : V(H.minimalFragments W) = V(H) \ W := rfl

lemma mem_minimalFragments : T ∈ E(H.minimalFragments W) ↔ Minimal (· ∈ (· \ W) '' E(H)) T := .rfl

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

/-- If `H` has finitely many edges, then its minimal fragments with respect to `W` cover `H`. -/
lemma minimalFragments_covers (hE : E(H).Finite) (W : Set α) : (H.minimalFragments W).Covers H :=
  fun _ he ↦ exists_mem_minimalFragments_subset hE he W

/-- If `H` has finitely many edges and `G` covers the minimal fragments of `H` with at most `k`
vertices, then `G` together with the minimal fragments with more than `k` vertices covers `H`. -/
lemma covers_sup_restrict_of_covers_restrict (hE : E(H).Finite) {k : ℕ}
    (hG : G.Covers ((H.minimalFragments W).restrict {T | T.ncard ≤ k})) :
    (G ⊔ (H.minimalFragments W).restrict {T | k < T.ncard}).Covers H := by
  refine Covers.trans ?_ (minimalFragments_covers hE W)
  intro T hT
  rcases le_or_gt T.ncard k with hk | hk
  · obtain ⟨f, hf, hfT⟩ := hG T ⟨hT, hk⟩
    exact ⟨f, .inl hf, hfT⟩
  · exact ⟨T, .inr ⟨hT, hk⟩, subset_rfl⟩

/-- If `W ∪ J` is independent in `H`, then `J \ W` is independent in the hypergraph of the minimal
fragments of `H` with respect to `W`. -/
lemma IsIndep.isIndep_minimalFragments (h : H.IsIndep (W ∪ J)) :
    (H.minimalFragments W).IsIndep (J \ W) := by
  refine ⟨sdiff_subset_sdiff_left (subset_union_right.trans h.subset_vertexSet), ?_⟩
  rintro _ ⟨⟨e, he, rfl⟩, -⟩ heJ
  exact h.not_subset he ((sdiff_subset_iff.1 heJ).trans (union_subset_union_right W sdiff_subset))

/-- If the vertex set of `H` is finite and the edges of `H` have at most `ℓ` vertices, then at most
`2 ^ ℓ` sets `T ⊆ Z` are minimal fragments of `H` with respect to `Z \ T`: all of them are contained
in an edge of `H` contained in `Z`. -/
lemma ncard_setOf_mem_minimalFragments_sdiff_le (hV : V(H).Finite) {ℓ : ℕ}
    (hH : ∀ e ∈ E(H), e.ncard ≤ ℓ) (Z : Set α) :
    {T | T ⊆ Z ∧ T ∈ E(H.minimalFragments (Z \ T))}.ncard ≤ 2 ^ ℓ := by
  obtain h | ⟨T₀, hT₀Z, hT₀⟩ :=
    eq_empty_or_nonempty {T | T ⊆ Z ∧ T ∈ E(H.minimalFragments (Z \ T))}
  · simp [h]
  obtain ⟨e, he, heT₀⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT₀
  have heZ : e ⊆ Z := (sdiff_subset_iff.1 (heT₀ ▸ hT₀Z)).trans (union_subset sdiff_subset le_rfl)
  have hef : e.Finite := hV.subset (subset_vertexSet_of_mem_edgeSet he)
  grw [← Nat.pow_le_pow_right zero_lt_two (hH e he), ← ncard_powerset e hef]
  refine ncard_le_ncard ?_ hef.finite_subsets
  rintro T ⟨hTZ, hT⟩
  apply subset_of_mem_minimalFragments hT he
  grind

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
