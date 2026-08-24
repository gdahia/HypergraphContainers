/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import HypergraphContainers.Weight

/-!
# The multipartite setting for asymmetric containers

This file sets up the language in which the multipartite asymmetric container lemma is stated:
a vertex set split into `n` *early* classes `V 0, …, V (n-1)` and one *last* class `Vl`, and the
*profiles* of the subsets of that vertex set.

Every hypergraph considered is `(1, …, 1, r₀)`-bounded: an edge meets each early class in at most
one vertex.  A profile is therefore recorded as a pair `(J, c)`, where `J` is the set of early
classes met and `c` is the number of vertices in the last class; this is the type `Prof n`.

## Main definitions

* `AsymmetricContainers.Coord n` : a vertex class, either an early one or the last one.
* `AsymmetricContainers.Prof n` : a profile, ordered coordinatewise.
* `AsymmetricContainers.Classes` : the vertex classes.
* `Classes.pf` : the profile of a set of vertices.
* `Classes.Thin` : a set meeting each early class in at most one vertex.
* `AsymmetricContainers.deg` : `deg 𝓕 P T` is the number of `E ∈ 𝓕` whose *remainder* `E \ P`
  contains `T`.

## Implementation notes

`deg` is the *guarded* codegree: `AsymmetricContainers.deg_eq` shows that it equals
`HypergraphContainers.codeg T 𝓕` when `T` is disjoint from the removed set `P`, and vanishes
otherwise.  The `P` argument therefore contributes nothing but the guard "`T` has not been
resolved yet", and the five monotonicity lemmas below are the corresponding `codeg` lemmas
together with the (anti)monotonicity of that guard.
-/

open Finset HypergraphContainers

namespace AsymmetricContainers

variable {α : Type*} {n : ℕ}

/-- A *coordinate*: one of the `n` early vertex classes, or the last class. -/
abbrev Coord (n : ℕ) := Option (Fin n)

/-- A *profile* `(|L ∩ V₁|, …, |L ∩ Vᵣ|)` of a set `L` of vertices meeting each early class at
most once: the set of early classes it meets, together with the number of its vertices in the
last class.  Profiles are ordered coordinatewise. -/
abbrev Prof (n : ℕ) := Finset (Fin n) × ℕ

/-- The profile `y + e_c` obtained from `y` by raising the coordinate `c` by one. -/
def addC : Coord n → Prof n → Prof n
  | some i, y => (insert i y.1, y.2)
  | none, y => (y.1, y.2 + 1)

/-- The order `|y| = ∑ᵢ yᵢ` of a profile. -/
def sz (y : Prof n) : ℕ := y.1.card + y.2

@[simp] lemma addC_some (i : Fin n) (y : Prof n) : addC (some i) y = (insert i y.1, y.2) := rfl
@[simp] lemma addC_none (y : Prof n) : addC none y = (y.1, y.2 + 1) := rfl

lemma prof_le_def {y z : Prof n} : y ≤ z ↔ y.1 ⊆ z.1 ∧ y.2 ≤ z.2 := Prod.le_def

lemma addC_mono (c : Coord n) {y z : Prof n} (h : y ≤ z) : addC c y ≤ addC c z := by
  cases c with
  | some i => exact ⟨insert_subset_insert _ h.1, h.2⟩
  | none => exact ⟨h.1, Nat.succ_le_succ h.2⟩

lemma le_addC (c : Coord n) (y : Prof n) : y ≤ addC c y := by
  cases c with
  | some i => exact ⟨subset_insert _ _, le_rfl⟩
  | none => exact ⟨subset_rfl, Nat.le_succ _⟩

lemma sz_addC_of_notMem {i : Fin n} {y : Prof n} (h : i ∉ y.1) :
    sz (addC (some i) y) = sz y + 1 := by
  simp [sz, addC, card_insert_of_notMem h, Nat.succ_add]

lemma sz_addC_none (y : Prof n) : sz (addC none y) = sz y + 1 := by
  simp [sz, addC, Nat.add_assoc]

/-- The vertex classes: `n` *early* classes together with a *last* class, pairwise disjoint. -/
structure Classes (α : Type*) (n : ℕ) where
  /-- The early vertex classes. -/
  V : Fin n → Finset α
  /-- The last vertex class. -/
  Vl : Finset α
  /-- Distinct early classes are disjoint. -/
  disjoint_V : ∀ i j, i ≠ j → Disjoint (V i) (V j)
  /-- Every early class is disjoint from the last class. -/
  disjoint_Vl : ∀ i, Disjoint (V i) Vl

namespace Classes

variable (C : Classes α n)

/-- The vertex class indexed by a coordinate. -/
def cls : Coord n → Finset α
  | some i => C.V i
  | none => C.Vl

@[simp] lemma cls_some (i : Fin n) : C.cls (some i) = C.V i := rfl
@[simp] lemma cls_none : C.cls none = C.Vl := rfl

/-- The whole vertex set `V₁ ⊔ ⋯ ⊔ Vᵣ`. -/
def all [DecidableEq α] : Finset α := (univ.biUnion C.V) ∪ C.Vl

lemma cls_subset_all [DecidableEq α] (c : Coord n) : C.cls c ⊆ C.all := by
  cases c with
  | some i => exact (subset_biUnion_of_mem C.V (mem_univ i)).trans subset_union_left
  | none => exact subset_union_right

/-- The scale `wᵢ` attached to a coordinate: the size of the class for an early coordinate, and
the parameter `m` for the last one. -/
def wc (m : ℕ) : Coord n → ℕ
  | some i => (C.V i).card
  | none => m

/-- The scale `wᵢ'` appearing in the conclusion: the size of the class for an early coordinate,
and the parameter `q` for the last one. -/
def wc' (q : ℕ) : Coord n → ℕ
  | some i => (C.V i).card
  | none => q

@[simp] lemma wc_some (m : ℕ) (i : Fin n) : C.wc m (some i) = (C.V i).card := rfl
@[simp] lemma wc_none (m : ℕ) : C.wc m none = m := rfl
@[simp] lemma wc'_some (q : ℕ) (i : Fin n) : C.wc' q (some i) = (C.V i).card := rfl
@[simp] lemma wc'_none (q : ℕ) : C.wc' q none = q := rfl

variable [DecidableEq α]

/-- A set of vertices is *thin* if it meets every early class in at most one vertex. -/
def Thin (T : Finset α) : Prop := ∀ i, (T ∩ C.V i).card ≤ 1

/-- The profile of a set of vertices. -/
def pf (T : Finset α) : Prof n :=
  (univ.filter fun i => (T ∩ C.V i).Nonempty, (T ∩ C.Vl).card)

@[simp] lemma mem_pf_fst {T : Finset α} {i : Fin n} :
    i ∈ (C.pf T).1 ↔ (T ∩ C.V i).Nonempty := by simp [pf]

@[simp] lemma pf_snd (T : Finset α) : (C.pf T).2 = (T ∩ C.Vl).card := rfl

lemma Thin.mono {C : Classes α n} {S T : Finset α} (hT : C.Thin T) (h : S ⊆ T) :
    C.Thin S := fun i =>
  le_trans (card_le_card (inter_subset_inter_right h)) (hT i)

lemma pf_mono {S T : Finset α} (h : S ⊆ T) : C.pf S ≤ C.pf T := by
  refine ⟨fun i hi => ?_, card_le_card (inter_subset_inter_right h)⟩
  simp only [mem_pf_fst] at hi ⊢
  exact hi.mono (inter_subset_inter_right h)

omit [DecidableEq α] in
lemma notMem_V_of_mem_V {i j : Fin n} {u : α} (hu : u ∈ C.V i) (hij : j ≠ i) : u ∉ C.V j :=
  fun h => (C.disjoint_V j i hij).notMem_of_mem_left_finset h hu

omit [DecidableEq α] in
lemma notMem_Vl_of_mem_V {i : Fin n} {u : α} (hu : u ∈ C.V i) : u ∉ C.Vl :=
  fun h => (C.disjoint_Vl i).notMem_of_mem_left_finset hu h

omit [DecidableEq α] in
lemma notMem_V_of_mem_Vl {i : Fin n} {u : α} (hu : u ∈ C.Vl) : u ∉ C.V i :=
  fun h => (C.disjoint_Vl i).notMem_of_mem_left_finset h hu

/-- Adding a vertex of an early class `V i` to a set raises its profile by `e i`. -/
lemma pf_insert_V {i : Fin n} {u : α} {T : Finset α} (hu : u ∈ C.V i) :
    C.pf (insert u T) = addC (some i) (C.pf T) := by
  refine Prod.ext ?_ ?_
  · ext j
    rcases eq_or_ne j i with rfl | hji
    · simp only [mem_pf_fst, addC_some, mem_insert, true_or, iff_true]
      exact ⟨u, mem_inter.2 ⟨mem_insert_self _ _, hu⟩⟩
    · rw [addC_some]
      simp only [mem_pf_fst, mem_insert, hji, false_or]
      rw [insert_inter_of_notMem (C.notMem_V_of_mem_V hu hji)]
  · rw [addC_some, pf_snd, pf_snd, insert_inter_of_notMem (C.notMem_Vl_of_mem_V hu)]

/-- Adding a new vertex of the last class to a set raises the last coordinate of its profile. -/
lemma pf_insert_Vl {u : α} {T : Finset α} (hu : u ∈ C.Vl) (huT : u ∉ T) :
    C.pf (insert u T) = addC none (C.pf T) := by
  refine Prod.ext ?_ ?_
  · ext j
    simp only [mem_pf_fst, addC_none]
    rw [insert_inter_of_notMem (C.notMem_V_of_mem_Vl hu)]
  · rw [addC_none, pf_snd, pf_snd, insert_inter_of_mem hu,
      card_insert_of_notMem fun hc => huT (mem_inter.1 hc).1]

lemma Thin.insert_V {C : Classes α n} {i : Fin n} {u : α} {T : Finset α} (hT : C.Thin T)
    (hu : u ∈ C.V i)
    (h : T ∩ C.V i = ∅) : C.Thin (insert u T) := by
  intro j
  rcases eq_or_ne j i with rfl | hji
  · rw [insert_inter_of_mem hu, h]
    simp
  · rw [insert_inter_of_notMem (C.notMem_V_of_mem_V hu hji)]
    exact hT j

lemma Thin.insert_Vl {C : Classes α n} {u : α} {T : Finset α} (hT : C.Thin T) (hu : u ∈ C.Vl) :
    C.Thin (insert u T) := by
  intro j
  rw [insert_inter_of_notMem (C.notMem_V_of_mem_Vl hu)]
  exact hT j

lemma pf_empty : C.pf (∅ : Finset α) = (∅, 0) := by
  refine Prod.ext ?_ rfl
  ext i
  simp

/-- A thin set of vertices has at most `|y|` elements, where `y` bounds its profile. -/
lemma card_le_sz {L : Finset α} (hL : L ⊆ C.all) (hthin : C.Thin L) {y : Prof n}
    (hy : C.pf L ≤ y) : L.card ≤ sz y := by
  have hsub : L ⊆ (univ.biUnion fun i => L ∩ C.V i) ∪ (L ∩ C.Vl) := by
    intro v hv
    rcases mem_union.1 (hL hv) with h | h
    · obtain ⟨i, _, hi⟩ := mem_biUnion.1 h
      exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ i, mem_inter.2 ⟨hv, hi⟩⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hv, h⟩)
  refine le_trans (card_le_card hsub) (le_trans (card_union_le _ _) ?_)
  have h1 : (univ.biUnion fun i => L ∩ C.V i).card ≤ y.1.card := by
    refine le_trans card_biUnion_le ?_
    have h2 : ∀ i ∈ univ \ (C.pf L).1, (L ∩ C.V i).card = 0 := by
      intro i hi
      rw [mem_sdiff] at hi
      rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
      exact fun hne => hi.2 (C.mem_pf_fst.2 hne)
    rw [← Finset.sum_subset (subset_univ (C.pf L).1) (fun i hi hni => h2 i (mem_sdiff.2 ⟨hi, hni⟩))]
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun i _ => hthin i) ?_
    simpa using card_le_card hy.1
  exact Nat.add_le_add h1 hy.2

end Classes

/-- `deg 𝓕 P T` is the number of members of `𝓕` whose remainder `E \ P` contains `T`.

In the container descent `𝓕` is a family of edges of the original hypergraph, `P` is the set of
vertices already recorded in the fingerprint, and `E \ P` is the part of `E` still to be
resolved. -/
def deg [DecidableEq α] (𝓕 : Finset (Finset α)) (P T : Finset α) : ℕ :=
  (𝓕.filter fun E => T ⊆ E \ P).card

variable [DecidableEq α]

/-- The removed set `P` influences `deg` only through the guard `Disjoint T P`: away from `P`,
`deg 𝓕 P T` is the plain codegree `HypergraphContainers.codeg T 𝓕` of `T` in `𝓕`.

This is not a `simp` lemma: it introduces an `if`, and would loop against `deg_empty`. -/
lemma deg_eq (𝓕 : Finset (Finset α)) (P T : Finset α) :
    deg 𝓕 P T = if Disjoint T P then codeg T 𝓕 else 0 := by
  rw [deg]
  split_ifs with h
  · exact congrArg card (filter_congr fun E _ => by simp [Finset.subset_sdiff, h])
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun _ _ hc => h (Finset.subset_sdiff.1 hc).2

lemma deg_mono_family {𝓕 𝓖 : Finset (Finset α)} (h : 𝓕 ⊆ 𝓖) (P T : Finset α) :
    deg 𝓕 P T ≤ deg 𝓖 P T := by
  rw [deg_eq, deg_eq]
  split_ifs
  · exact codeg_mono_family h T
  · exact le_rfl

lemma deg_mono_set {𝓕 : Finset (Finset α)} {P S T : Finset α} (h : S ⊆ T) :
    deg 𝓕 P T ≤ deg 𝓕 P S := by
  rw [deg_eq, deg_eq]
  split_ifs with h₁ h₂ h₂
  · exact codeg_mono_set h 𝓕
  · exact absurd (h₁.mono_left h) h₂
  · exact Nat.zero_le _
  · exact le_rfl

@[simp] lemma deg_empty (P T : Finset α) : deg ∅ P T = 0 := by simp [deg]

lemma deg_union_le (𝓕 𝓖 : Finset (Finset α)) (P T : Finset α) :
    deg (𝓕 ∪ 𝓖) P T ≤ deg 𝓕 P T + deg 𝓖 P T := by
  rw [deg_eq, deg_eq, deg_eq]
  split_ifs
  · exact codeg_union_le T 𝓕 𝓖
  · exact Nat.zero_le _

/-- Enlarging the removed set can only lower the degree: the guard `Disjoint T ·` is antitone. -/
lemma deg_mono_removed {𝓕 : Finset (Finset α)} {P Q T : Finset α} (h : P ⊆ Q) :
    deg 𝓕 Q T ≤ deg 𝓕 P T := by
  rw [deg_eq, deg_eq]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd (h₁.mono_right h) h₂
  · exact Nat.zero_le _
  · exact le_rfl

end AsymmetricContainers
