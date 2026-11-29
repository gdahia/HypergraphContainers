/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
import Mathlib.Order.WellFoundedSet

/-!
# Independent sets, covers and minimal edges of hypergraphs

Let `H` be a hypergraph. A set of vertices of `H` is independent if it contains no edge of `H`, and
`ℐ(H)` is the family of independent sets. A hypergraph `G` covers `H` if every edge of `H` contains
an edge of `G`, so that every independent set of `G` inside `V(H)` is independent in `H`.

Removing a set `W` from the vertices and from every edge of `H` gives the hypergraph `∂*_W H`. A set
`J` disjoint from `W` is independent in `∂*_W H` exactly when `J ∪ W` is independent in `H`. The
inclusion-minimal edges of `H` form a hypergraph with the same independent sets.

## Main definitions

* `Hypergraph.IsIndep H I`: the set `I` is independent in `H`.
* `Hypergraph.indepSets H`: the family `ℐ(H)` of independent sets of `H`.
* `Hypergraph.Covers G H`: every edge of `H` contains an edge of `G`.
* `Hypergraph.induce H C`: the subhypergraph `H[C]` induced by `C`, with vertex set `C`.
* `Hypergraph.restrict H F`: the hypergraph with the vertices of `H` and the edges of `H` in `F`.
* `Hypergraph.IsUniform H r`: every edge of `H` has `r` vertices.
* `Hypergraph.sdiff H W`: the hypergraph `∂*_W H` with vertices `V(H) \ W` and edges `e \ W`.
* `Hypergraph.minimal H`: the hypergraph of the inclusion-minimal edges of `H`.
* `G ⊔ H`: the union of two hypergraphs.

## Main statements

* `Hypergraph.isIndep_sdiff_iff`: `J` is independent in `∂*_W H` if and only if `J` avoids `W` and
  `J ∪ W` is independent in `H`.
* `Hypergraph.isIndep_minimal_iff`: `H` and its minimal edges have the same independent sets.
-/

@[expose] public section

open Set

variable {α : Type*}

namespace Hypergraph

variable {G H K : Hypergraph α} {C I J W e : Set α} {F : Set (Set α)} {r : ℕ}

/-- A hypergraph with finitely many vertices has finitely many edges. -/
lemma finite_edgeSet (hV : V(H).Finite) : E(H).Finite :=
  hV.finite_subsets.subset edgeSet_subset_powerset_vertexSet

/-! ### Independent sets -/

/-- A set `I` is independent in `H` if it is a set of vertices of `H` that contains no edge of `H`.
-/
def IsIndep (H : Hypergraph α) (I : Set α) : Prop :=
  I ⊆ V(H) ∧ ∀ e ∈ E(H), ¬e ⊆ I

/-- The family `ℐ(H)` of independent sets of `H`. -/
def indepSets (H : Hypergraph α) : Set (Set α) :=
  {I | H.IsIndep I}

@[simp]
lemma mem_indepSets : I ∈ H.indepSets ↔ H.IsIndep I := .rfl

lemma IsIndep.subset_vertexSet (hI : H.IsIndep I) : I ⊆ V(H) :=
  hI.1

lemma IsIndep.not_subset (hI : H.IsIndep I) (he : e ∈ E(H)) : ¬e ⊆ I :=
  hI.2 e he

/-- A subset of an independent set is independent. -/
lemma IsIndep.mono (hI : H.IsIndep I) (hJI : J ⊆ I) : H.IsIndep J :=
  ⟨hJI.trans hI.1, fun e he heJ ↦ hI.2 e he (heJ.trans hJI)⟩

/-- The family `ℐ(H)` of independent sets is a lower set. -/
lemma isLowerSet_indepSets (H : Hypergraph α) : IsLowerSet H.indepSets :=
  fun _ _ hJI hI ↦ IsIndep.mono hI hJI

/-! ### Covers -/

/-- A hypergraph `G` covers `H` if every edge of `H` contains an edge of `G`. -/
def Covers (G H : Hypergraph α) : Prop :=
  ∀ e ∈ E(H), ∃ f ∈ E(G), f ⊆ e

@[refl]
lemma Covers.refl (H : Hypergraph α) : H.Covers H :=
  fun e he ↦ ⟨e, he, subset_rfl⟩

lemma Covers.trans (hGH : G.Covers H) (hHK : H.Covers K) : G.Covers K := by
  intro e he
  obtain ⟨f, hf, hfe⟩ := hHK e he
  obtain ⟨g, hg, hgf⟩ := hGH f hf
  exact ⟨g, hg, hgf.trans hfe⟩

/-- If `G` covers `H`, then a set of vertices of `H` that is independent in `G` is independent in
`H`. -/
lemma Covers.isIndep (h : G.Covers H) (hI : G.IsIndep I) (hIH : I ⊆ V(H)) : H.IsIndep I := by
  refine ⟨hIH, fun e he heI ↦ ?_⟩
  obtain ⟨f, hf, hfe⟩ := h e he
  exact hI.not_subset hf (hfe.trans heI)

/-! ### Constructions -/

/-- The union `G ⊔ H` of two hypergraphs, whose vertices and edges are those of `G` or of `H`. -/
instance instMax : Max (Hypergraph α) where
  max G H :=
    { vertexSet := V(G) ∪ V(H)
      edgeSet := E(G) ∪ E(H)
      subset_vertexSet_of_mem_edgeSet' := by
        rintro e (he | he)
        · exact (subset_vertexSet_of_mem_edgeSet he).trans subset_union_left
        · exact (subset_vertexSet_of_mem_edgeSet he).trans subset_union_right }

@[simp]
lemma edgeSet_sup (G H : Hypergraph α) : E(G ⊔ H) = E(G) ∪ E(H) := rfl

/-- The subhypergraph `H[C]` of `H` induced by a set `C`: its vertex set is `C` and its edges are
the edges of `H` contained in `C`. -/
@[simps]
def induce (H : Hypergraph α) (C : Set α) : Hypergraph α where
  vertexSet := C
  edgeSet := {e ∈ E(H) | e ⊆ C}
  subset_vertexSet_of_mem_edgeSet' _ he := he.2

lemma mem_edgeSet_induce : e ∈ E(H.induce C) ↔ e ∈ E(H) ∧ e ⊆ C := .rfl

/-- The hypergraph with the vertices of `H` and the edges of `H` in `F`. -/
@[simps]
def restrict (H : Hypergraph α) (F : Set (Set α)) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := E(H) ∩ F
  subset_vertexSet_of_mem_edgeSet' _ he := subset_vertexSet_of_mem_edgeSet he.1

lemma mem_edgeSet_restrict : e ∈ E(H.restrict F) ↔ e ∈ E(H) ∧ e ∈ F := .rfl

/-- A hypergraph is `r`-uniform if each of its edges has `r` vertices. -/
def IsUniform (H : Hypergraph α) (r : ℕ) : Prop :=
  ∀ e ∈ E(H), e.ncard = r

/-- A hypergraph is `r`-bounded if each of its edges has at most `r` vertices. -/
def IsBounded (H : Hypergraph α) (r : ℕ) : Prop :=
  ∀ e ∈ E(H), e.ncard ≤ r

lemma IsUniform.isBounded {r : ℕ} (hH : H.IsUniform r) : H.IsBounded r :=
  fun e he ↦ (hH e he).le

/-! ### Removing a set of vertices -/

/-- The hypergraph `∂*_W H` obtained from `H` by removing the vertices of `W` from its vertex set
and from each of its edges. -/
@[simps]
def sdiff (H : Hypergraph α) (W : Set α) : Hypergraph α where
  vertexSet := V(H) \ W
  edgeSet := (· \ W) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩
    exact sdiff_subset_sdiff_left (subset_vertexSet_of_mem_edgeSet he)

/-- A set `J` is independent in `∂*_W H` if and only if `J` avoids `W` and `J ∪ W` is independent in
`H`. -/
lemma isIndep_sdiff_iff (hW : W ⊆ V(H)) :
    (H.sdiff W).IsIndep J ↔ Disjoint J W ∧ H.IsIndep (J ∪ W) := by
  simp only [IsIndep, sdiff_vertexSet, sdiff_edgeSet, forall_mem_image, sdiff_subset_iff,
    subset_sdiff, union_subset_iff, union_comm W J]
  tauto

/-! ### Minimal edges -/

/-- The hypergraph of the inclusion-minimal edges of `H`, with the vertices of `H`. -/
@[simps]
def minimal (H : Hypergraph α) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := {e | Minimal (· ∈ E(H)) e}
  subset_vertexSet_of_mem_edgeSet' _ he := subset_vertexSet_of_mem_edgeSet he.prop

/-- If `H` has finitely many edges, then every edge of `H` contains a minimal edge. -/
lemma exists_mem_minimal_subset (hE : E(H).Finite) (he : e ∈ E(H)) :
    ∃ f ∈ E(H.minimal), f ⊆ e := by
  obtain ⟨f, hfe, hf⟩ := hE.isPWO.exists_le_minimal he
  exact ⟨f, hf, hfe⟩

/-- If `H` has finitely many edges, then its minimal edges cover `H`. -/
lemma covers_minimal (hE : E(H).Finite) : H.minimal.Covers H :=
  fun _ he ↦ exists_mem_minimal_subset hE he

/-- Every hypergraph covers the hypergraph of its minimal edges. -/
private lemma Covers.minimal (H : Hypergraph α) : H.Covers H.minimal :=
  fun e he ↦ ⟨e, he.prop, subset_rfl⟩

/-- A hypergraph with finitely many edges has the same independent sets as the hypergraph of its
minimal edges. -/
lemma isIndep_minimal_iff (hE : E(H).Finite) : H.minimal.IsIndep I ↔ H.IsIndep I :=
  ⟨fun hI ↦ (covers_minimal hE).isIndep hI hI.subset_vertexSet,
    fun hI ↦ (Covers.minimal H).isIndep hI hI.subset_vertexSet⟩

end Hypergraph
