/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset

/-!
# Finite multihypergraphs and Boolean constraints

A multihypergraph is a finset of tagged edges. The tag keeps occurrences distinct when different
links have the same underlying vertex set. Boolean constraints are lifted to ordinary edges on
`α × Bool`; realised literal sets are independent exactly when the assignments satisfy all
constraints.
-/

open Finset

namespace HypergraphContainers.Asymmetric

/-- An occurrence of an edge. The second coordinate distinguishes parallel edges. -/
abbrev TaggedEdge (α : Type*) := Finset α × ℕ

/-- A finite multihypergraph, represented by tagged edge occurrences. -/
abbrev MultiFamily (α : Type*) := Finset (TaggedEdge α)

namespace MultiFamily

variable {α ι : Type*} [DecidableEq α]

/-- The number of edge occurrences containing `T`. -/
def degree (H : MultiFamily α) (T : Finset α) : ℕ := {e ∈ H | T ⊆ e.1}.card

@[simp]
lemma degree_empty (H : MultiFamily α) : H.degree ∅ = H.card := by simp [degree]

@[simp]
lemma degree_zero (T : Finset α) : (∅ : MultiFamily α).degree T = 0 := by simp [degree]

lemma degree_mono_family {H G : MultiFamily α} (hHG : H ⊆ G) (T : Finset α) :
    H.degree T ≤ G.degree T := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ hHG

lemma degree_union_le (H G : MultiFamily α) (T : Finset α) :
    (H ∪ G).degree T ≤ H.degree T + G.degree T := by
  rw [degree, degree, degree, Finset.filter_union]
  exact Finset.card_union_le _ _

lemma degree_eq_zero_iff {H : MultiFamily α} {T : Finset α} :
    H.degree T = 0 ↔ ∀ e ∈ H, ¬ T ⊆ e.1 := by
  rw [degree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

lemma degree_anti {H : MultiFamily α} {S T : Finset α} (hST : S ⊆ T) :
    H.degree T ≤ H.degree S := by
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1,
    hST.trans (Finset.mem_filter.1 he).2⟩

/-- The number of vertices of `E` in part `i`. -/
def profile [DecidableEq ι] (part : α → ι) (E : Finset α) (i : ι) : ℕ :=
  {v ∈ E | part v = i}.card

/-- Every edge occurrence has the prescribed multipartite profile. -/
def IsUniform [DecidableEq ι] (part : α → ι) (k : ι → ℕ) (H : MultiFamily α) : Prop :=
  ∀ e ∈ H, ∀ i, profile part e.1 i = k i

/-- A set has a prescribed multipartite profile. -/
def HasProfile [DecidableEq ι] (part : α → ι) (ell : ι → ℕ) (T : Finset α) : Prop :=
  ∀ i, profile part T i = ell i

/-- Maximum degree among subsets of `V` with profile `ell` (zero if there is no such subset). -/
noncomputable def maxDegree [DecidableEq ι] (V : Finset α) (part : α → ι) (ell : ι → ℕ)
    (H : MultiFamily α) : ℕ := by
  classical
  exact (V.powerset.filter (HasProfile part ell)).sup H.degree

lemma degree_le_maxDegree [DecidableEq ι] {V T : Finset α} {part : α → ι} {ell : ι → ℕ}
    {H : MultiFamily α} (hTV : T ⊆ V) (hprof : HasProfile part ell T) :
    H.degree T ≤ H.maxDegree V part ell := by
  classical
  rw [maxDegree]
  apply Finset.le_sup
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTV, hprof⟩

/-- The vertices occurring in at least one edge. -/
def vertices (H : MultiFamily α) : Finset α := H.biUnion (fun e ↦ e.1)

lemma mem_vertices {H : MultiFamily α} {v : α} :
    v ∈ H.vertices ↔ ∃ e ∈ H, v ∈ e.1 := by simp [vertices]

/-- A vertex set is independent if it contains no edge occurrence. -/
def IsIndep (H : MultiFamily α) (I : Finset α) : Prop := ∀ e ∈ H, ¬ e.1 ⊆ I

omit [DecidableEq α] in
lemma isIndep_mono {H : MultiFamily α} {I J : Finset α} (hH : H.IsIndep J) (hIJ : I ⊆ J) :
    H.IsIndep I := by
  intro e he hsub
  exact hH e he (hsub.trans hIJ)

end MultiFamily

/-! ## Boolean constraints and their literal lift -/

/-- A Boolean constraint forbidding zero on `zero` and one on `one`. -/
structure Constraint (α : Type*) where
  zero : Finset α
  one : Finset α
  disjoint : Disjoint zero one

namespace Constraint

variable {α : Type*} [DecidableEq α]

instance : DecidableEq (Constraint α) := fun E F ↦ by
  cases E with
  | mk E0 E1 hE =>
    cases F with
    | mk F0 F1 hF =>
      exact decidable_of_iff (E0 = F0 ∧ E1 = F1) (by simp)

/-- The literal corresponding to value `c` at `v`. -/
def literal (c : Bool) (v : α) : α × Bool := (v, c)

/-- The ordinary edge on literals associated to a constraint. -/
def toEdge (E : Constraint α) : Finset (α × Bool) :=
  E.zero.image (literal false) ∪ E.one.image (literal true)

@[simp]
lemma mem_toEdge {E : Constraint α} {v : α} {c : Bool} :
    (v, c) ∈ E.toEdge ↔ (c = false ∧ v ∈ E.zero) ∨ (c = true ∧ v ∈ E.one) := by
  cases c <;> simp [toEdge, literal]

/-- An assignment violates a constraint. -/
def Violates (h : α → Bool) (E : Constraint α) : Prop :=
  (∀ v ∈ E.zero, h v = false) ∧ ∀ v ∈ E.one, h v = true

/-- An assignment satisfies a constraint. -/
def Satisfies (h : α → Bool) (E : Constraint α) : Prop := ¬ E.Violates h

/-- The set containing the unique realised literal at every vertex of `V`. -/
def literalSet (V : Finset α) (h : α → Bool) : Finset (α × Bool) :=
  V.attach.image fun v ↦ (v.1, h v.1)

@[simp]
lemma mem_literalSet {V : Finset α} {h : α → Bool} {v : α} {c : Bool} :
    (v, c) ∈ literalSet V h ↔ v ∈ V ∧ h v = c := by simp [literalSet]

lemma toEdge_subset_literalSet_iff {V : Finset α} {h : α → Bool} {E : Constraint α}
    (hE0V : E.zero ⊆ V) (hE1V : E.one ⊆ V) :
    E.toEdge ⊆ literalSet V h ↔ E.Violates h := by
  constructor
  · intro hsub
    constructor
    · intro v hv
      exact (mem_literalSet.1 (hsub (mem_toEdge.2 (Or.inl ⟨rfl, hv⟩)))).2
    · intro v hv
      exact (mem_literalSet.1 (hsub (mem_toEdge.2 (Or.inr ⟨rfl, hv⟩)))).2
  · rintro ⟨h0, h1⟩ ⟨v, c⟩ hvc
    cases c with
    | false =>
      have hv : v ∈ E.zero := by simpa using hvc
      exact mem_literalSet.2 ⟨hE0V hv, h0 _ hv⟩
    | true =>
      have hv : v ∈ E.one := by simpa using hvc
      exact mem_literalSet.2 ⟨hE1V hv, h1 _ hv⟩

end Constraint

/-- A finite family of Boolean constraints. -/
abbrev ConstraintFamily (α : Type*) := Finset (Constraint α)

namespace ConstraintFamily

variable {α : Type*} [DecidableEq α]

/-- All assignments satisfying every constraint. -/
def Satisfies (H : ConstraintFamily α) (h : α → Bool) : Prop :=
  ∀ E ∈ H, E.Satisfies h

/-- The literal lift. Distinct constraints have distinct literal edges, so tag zero suffices. -/
def literalLift (H : ConstraintFamily α) : MultiFamily (α × Bool) :=
  H.image fun E ↦ (E.toEdge, 0)

lemma literalLift_isIndep_iff {V : Finset α} {H : ConstraintFamily α} {h : α → Bool}
    (hHV : ∀ E ∈ H, E.zero ⊆ V ∧ E.one ⊆ V) :
    H.literalLift.IsIndep (Constraint.literalSet V h) ↔ H.Satisfies h := by
  constructor
  · intro hind E hE hviol
    let e : TaggedEdge (α × Bool) := (E.toEdge, 0)
    apply hind e
    · exact Finset.mem_image.2 ⟨E, hE, rfl⟩
    · exact (Constraint.toEdge_subset_literalSet_iff (hHV E hE).1 (hHV E hE).2).2 hviol
  · intro hsat e he hsub
    obtain ⟨E, hE, heq⟩ := Finset.mem_image.1 he
    subst e
    apply hsat E hE
    exact (Constraint.toEdge_subset_literalSet_iff
      (hHV E hE).1 (hHV E hE).2).1 hsub

end ConstraintFamily

end HypergraphContainers.Asymmetric
