/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Profile
import Mathlib.Data.Finset.Max

/-!
# One phase of asymmetric rank reduction

This is the reusable state machine in the Morris--Samotij--Saxton and multipartite proofs.  A
phase repeatedly queries a maximum-degree vertex in its active part.  A positive answer records
the vertex and transfers its (tagged) link to the next-rank family; a negative answer records an
excluded vertex.  After either answer, all edges containing the queried vertex or a saturated
lower-rank set are removed.

The implementation deliberately keeps the numerical saturation threshold abstract.  Its
structural properties (termination, fingerprint bounds, uniformity, and independence) therefore
apply unchanged to both specializations.
-/

open Finset

namespace HypergraphContainers.Asymmetric

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Inhabited α]

/-- Vertices in the active part that occur in the working family. -/
def activeVertices (part : α → ι) (c : ι) (A : MultiFamily α) : Finset α :=
  A.vertices.filter fun v ↦ part v = c

@[simp]
lemma mem_activeVertices {part : α → ι} {c : ι} {A : MultiFamily α} {v : α} :
    v ∈ activeVertices part c A ↔ part v = c ∧ ∃ e ∈ A, v ∈ e.1 := by
  rw [activeVertices, Finset.mem_filter, MultiFamily.mem_vertices]
  aesop

/-- A maximum-degree vertex of the active part. -/
def IsPivot (part : α → ι) (c : ι) (A : MultiFamily α) (v : α) : Prop :=
  v ∈ activeVertices part c A ∧
    ∀ w ∈ activeVertices part c A, A.degree {w} ≤ A.degree {v}

lemma activeVertices_nonempty {part : α → ι} {c : ι} {schedule : List ι}
    {A : MultiFamily α} (hA : A.Nonempty)
    (hunif : A.IsUniform part (countProfile (c :: schedule))) :
    (activeVertices part c A).Nonempty := by
  obtain ⟨e, he⟩ := hA
  have hcard := hunif e he c
  rw [MultiFamily.profile, countProfile_cons, if_pos rfl] at hcard
  have hfilter : (e.1.filter fun v ↦ part v = c).Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  obtain ⟨v, hv⟩ := hfilter
  have hv' := Finset.mem_filter.1 hv
  exact ⟨v, mem_activeVertices.2 ⟨hv'.2, e, he, hv'.1⟩⟩

lemma exists_isPivot {part : α → ι} {c : ι} {A : MultiFamily α}
    (hA : (activeVertices part c A).Nonempty) : ∃ v, IsPivot part c A v := by
  classical
  obtain ⟨v, hv, hmax⟩ :=
    Finset.exists_max_image (activeVertices part c A) (fun v ↦ A.degree {v}) hA
  exact ⟨v, hv, hmax⟩

/-- The canonical maximum-degree query. It is only inspected when the working family is nonempty. -/
noncomputable def pivot (part : α → ι) (c : ι) (A : MultiFamily α) : α :=
  if h : (activeVertices part c A).Nonempty then Classical.choose (exists_isPivot h)
  else default

lemma isPivot_pivot {part : α → ι} {c : ι} {A : MultiFamily α}
    (hA : (activeVertices part c A).Nonempty) : IsPivot part c A (pivot part c A) := by
  classical
  rw [pivot, dif_pos hA]
  exact Classical.choose_spec (exists_isPivot hA)

/-- Parameters fixed during one rank-reduction phase. -/
structure PhaseParams (α ι : Type*) [DecidableEq α] where
  /-- Ambient finite vertex set. -/
  V : Finset α
  /-- Multipartite labelling. -/
  part : α → ι
  /-- Part queried in this phase. -/
  active : ι
  /-- Remaining phase schedule after the active occurrence is removed. -/
  tail : List ι
  /-- Maximum number of positive answers. -/
  budget : ℕ
  /-- Twice the saturation threshold for each lower-rank set. -/
  threshold : Finset α → ℕ

/-- Mutable state of one phase. -/
structure PhaseState (α : Type*) [DecidableEq α] where
  /-- Current working family of the old profile. -/
  work : MultiFamily α
  /-- Accumulated tagged links of the next profile. -/
  links : MultiFamily α
  /-- Positive queried vertices. -/
  positive : Finset α
  /-- Negative queried vertices. -/
  negative : Finset α
  /-- Query number, used to make link tags globally unique inside the phase. -/
  nextTag : ℕ

namespace PhaseParams

variable (P : PhaseParams α ι)

/-- A lower-rank set whose degree has crossed its prescribed threshold. -/
def Saturated (G : MultiFamily α) (T : Finset α) : Prop :=
  T.Nonempty ∧ T ⊆ P.V ∧ P.threshold T ≤ 2 * G.degree T

/-- All saturated lower-rank sets; finiteness is inherited from the ambient vertex set. -/
noncomputable def saturatedSets (G : MultiFamily α) : Finset (Finset α) := by
  classical
  exact P.V.powerset.filter (P.Saturated G)

@[simp]
lemma mem_saturatedSets {G : MultiFamily α} {T : Finset α} :
    T ∈ P.saturatedSets G ↔ P.Saturated G T := by
  classical
  constructor
  · intro h
    rw [saturatedSets] at h
    exact (Finset.mem_filter.1 h).2
  · intro h
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h.2.1, h⟩

/-- Cleanup after querying `v`: discard queried edges and edges containing a saturated set. -/
noncomputable def cleanup (v : α) (G A : MultiFamily α) : MultiFamily α := by
  classical
  exact A.filter fun e ↦ v ∉ e.1 ∧ ∀ T ∈ P.saturatedSets G, ¬ T ⊆ e.1

lemma cleanup_subset (v : α) (G A : MultiFamily α) : P.cleanup v G A ⊆ A :=
  Finset.filter_subset _ _

lemma not_mem_edge_cleanup {v : α} {G A : MultiFamily α} {e : TaggedEdge α}
    (he : e ∈ P.cleanup v G A) : v ∉ e.1 := (Finset.mem_filter.1 he).2.1

/-- The phase stops after exhausting its positive budget or its working family. -/
def Stopped (st : PhaseState α) : Prop :=
  P.budget ≤ st.positive.card ∨ st.work = ∅

noncomputable instance (st : PhaseState α) : Decidable (P.Stopped st) :=
  Classical.propDecidable _

/-- One maximum-degree query and saturation cleanup. -/
noncomputable def step (I : Finset α) (st : PhaseState α) : PhaseState α :=
  if P.Stopped st then st
  else
    let v := pivot P.part P.active st.work
    let positive := v ∈ I
    let G := if positive then st.links ∪ taggedLink st.nextTag v st.work else st.links
    { work := P.cleanup v G st.work
      links := G
      positive := if positive then insert v st.positive else st.positive
      negative := if positive then st.negative else insert v st.negative
      nextTag := st.nextTag + 1 }

/-- Initial state of a phase. -/
def initial (_P : PhaseParams α ι) (A : MultiFamily α) : PhaseState α :=
  { work := A, links := ∅, positive := ∅, negative := ∅, nextTag := 0 }

/-- State after `n` queries (with stopped states fixed). -/
noncomputable def runAt (I : Finset α) (A : MultiFamily α) (n : ℕ) : PhaseState α :=
  (P.step I)^[n] (P.initial A)

/-- A phase uses one more round than there are initial edges; strict work-family decrease makes this
ample even when the positive budget is never reached. -/
noncomputable def run (I : Finset α) (A : MultiFamily α) : PhaseState α :=
  P.runAt I A (A.card + 1)

@[simp]
lemma runAt_zero (I : Finset α) (A : MultiFamily α) : P.runAt I A 0 = P.initial A := rfl

@[simp]
lemma runAt_succ (I : Finset α) (A : MultiFamily α) (n : ℕ) :
    P.runAt I A (n + 1) = P.step I (P.runAt I A n) :=
  Function.iterate_succ_apply' _ _ _

@[simp]
lemma step_of_stopped {I : Finset α} {st : PhaseState α} (h : P.Stopped st) :
    P.step I st = st := by simp [step, h]

lemma step_work_subset (I : Finset α) (st : PhaseState α) :
    (P.step I st).work ⊆ st.work := by
  rw [step]
  split
  · exact Finset.Subset.rfl
  · exact P.cleanup_subset _ _ _

lemma step_work_ssubset {I : Finset α} {st : PhaseState α}
    (hunif : st.work.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hstop : ¬ P.Stopped st) : (P.step I st).work ⊂ st.work := by
  have hstop' : st.positive.card < P.budget ∧ st.work ≠ ∅ := by
    rw [Stopped, not_or, not_le] at hstop
    exact hstop
  have hwork : st.work.Nonempty := Finset.nonempty_iff_ne_empty.mpr hstop'.2
  have hav := activeVertices_nonempty hwork hunif
  have hpiv := isPivot_pivot hav
  obtain ⟨e, he, hve⟩ := (mem_activeVertices.1 hpiv.1).2
  refine (Finset.ssubset_iff_of_subset (P.step_work_subset I st)).2 ⟨e, he, ?_⟩
  rw [PhaseParams.step, if_neg hstop]
  dsimp only
  split_ifs <;> intro heclean <;> exact P.not_mem_edge_cleanup heclean hve

lemma step_links_mono (I : Finset α) (st : PhaseState α) :
    st.links ⊆ (P.step I st).links := by
  rw [step]
  split
  · exact Finset.Subset.rfl
  · dsimp only
    split <;> simp

lemma step_positive_mono (I : Finset α) (st : PhaseState α) :
    st.positive ⊆ (P.step I st).positive := by
  rw [step]
  split
  · exact Finset.Subset.rfl
  · dsimp only
    split <;> simp

lemma step_negative_mono (I : Finset α) (st : PhaseState α) :
    st.negative ⊆ (P.step I st).negative := by
  rw [step]
  split
  · exact Finset.Subset.rfl
  · dsimp only
    split <;> simp

/-- Invariants needed independently of the numerical progress calculation. -/
structure Inv (I : Finset α) (st : PhaseState α) : Prop where
  work_uniform : st.work.IsUniform P.part (countProfile (P.active :: P.tail))
  work_indep : st.work.IsIndep I
  links_uniform : st.links.IsUniform P.part (countProfile P.tail)
  links_indep : st.links.IsIndep I
  positive_subset : st.positive ⊆ I
  negative_disjoint : Disjoint st.negative I
  positive_card : st.positive.card ≤ P.budget

/-- The old-rank codegree bound needed for transferring degrees to the next rank.  The factor two
is the integral form of the threshold recursion `D' ≥ 2 D`. -/
def WorkBound (A : MultiFamily α) : Prop :=
  ∀ T, T.Nonempty → T ⊆ P.V → ∀ v ∈ activeVertices P.part P.active A, v ∉ T →
    2 * A.degree (insert v T) ≤ P.threshold T

lemma WorkBound.mono {A B : MultiFamily α} (hA : P.WorkBound A) (hBA : B ⊆ A) :
    P.WorkBound B := by
  intro T hTne hTV v hvB hvT
  apply (Nat.mul_le_mul_left 2 (MultiFamily.degree_mono_family hBA _)).trans
  exact hA T hTne hTV v
    (mem_activeVertices.2 ⟨(mem_activeVertices.1 hvB).1,
      (mem_activeVertices.1 hvB).2.imp fun _ he ↦ ⟨hBA he.1, he.2⟩⟩) hvT

/-- Numerical invariant of the saturation cleanup. -/
structure DegreeInv (st : PhaseState α) : Prop where
  links_degree : ∀ T, T.Nonempty → T ⊆ P.V → st.links.degree T ≤ P.threshold T
  avoids_saturated : ∀ e ∈ st.work, ∀ T, P.Saturated st.links T → ¬ T ⊆ e.1

lemma degreeInv_initial {A : MultiFamily α}
    (hpos : ∀ T, T.Nonempty → T ⊆ P.V → 0 < P.threshold T) :
    P.DegreeInv (P.initial A) := by
  refine ⟨?_, ?_⟩
  · intro T _ _
    simp [initial, MultiFamily.degree]
  · intro e he T hsat
    have hz : (P.initial A).links.degree T = 0 := by simp [initial]
    simp [Saturated, hz] at hsat
    intro _
    exact (hpos T hsat.1 hsat.2.1).ne' hsat.2.2

private lemma taggedLink_degree_eq_zero_of_mem {j : ℕ} {v : α} {A : MultiFamily α}
    {T : Finset α} (hvT : v ∈ T) : (taggedLink j v A).degree T = 0 := by
  rw [MultiFamily.degree_eq_zero_iff]
  intro e he hTe
  obtain ⟨f, -, -, rfl⟩ := mem_taggedLink.1 he
  have : v ∈ f.1.erase v := hTe hvT
  simpa using this

private lemma taggedLink_degree_eq_zero_of_avoids {j : ℕ} {v : α} {A : MultiFamily α}
    {T : Finset α} (havoid : ∀ e ∈ A, ¬ T ⊆ e.1) :
    (taggedLink j v A).degree T = 0 := by
  rw [MultiFamily.degree_eq_zero_iff]
  intro e he hTe
  obtain ⟨f, hf, -, rfl⟩ := mem_taggedLink.1 he
  apply havoid f hf
  exact hTe.trans (Finset.erase_subset v f.1)

lemma DegreeInv.step {I : Finset α} {st : PhaseState α} (hdeg : P.DegreeInv st)
    (hinv : P.Inv I st) (hbound : P.WorkBound st.work) :
    P.DegreeInv (P.step I st) := by
  by_cases hstop : P.Stopped st
  · simpa [P.step_of_stopped hstop] using hdeg
  have hstop' : st.positive.card < P.budget ∧ st.work ≠ ∅ := by
    rw [Stopped, not_or, not_le] at hstop
    exact hstop
  have hwork : st.work.Nonempty := Finset.nonempty_iff_ne_empty.mpr hstop'.2
  have hav := activeVertices_nonempty hwork hinv.work_uniform
  have hpiv := isPivot_pivot hav
  let v := pivot P.part P.active st.work
  rw [PhaseParams.step, if_neg hstop]
  dsimp only
  split_ifs with hpositive
  · have hGdeg : ∀ T, T.Nonempty → T ⊆ P.V →
        (st.links ∪ taggedLink st.nextTag v st.work).degree T ≤ P.threshold T := by
      intro T hTne hTV
      have hold := hdeg.links_degree T hTne hTV
      have hunion := MultiFamily.degree_union_le st.links (taggedLink st.nextTag v st.work) T
      by_cases hvT : v ∈ T
      · rw [taggedLink_degree_eq_zero_of_mem hvT, Nat.add_zero] at hunion
        exact hunion.trans hold
      · by_cases hsat : P.Saturated st.links T
        · have hzero : (taggedLink st.nextTag v st.work).degree T = 0 :=
            taggedLink_degree_eq_zero_of_avoids (fun e he ↦ hdeg.avoids_saturated e he T hsat)
          rw [hzero, Nat.add_zero] at hunion
          exact hunion.trans hold
        · have hbelow : 2 * st.links.degree T < P.threshold T := by
            simp only [Saturated, hTne, hTV, true_and, not_le] at hsat
            exact hsat
          have hinc : 2 * (taggedLink st.nextTag v st.work).degree T ≤ P.threshold T := by
            rw [degree_taggedLink hvT]
            exact hbound T hTne hTV v hpiv.1 hvT
          omega
    refine ⟨hGdeg, ?_⟩
    intro e he T hsat hTe
    exact (Finset.mem_filter.1 he).2.2 T (P.mem_saturatedSets.2 hsat) hTe
  · refine ⟨hdeg.links_degree, ?_⟩
    intro e he T hsat hTe
    exact (Finset.mem_filter.1 he).2.2 T (P.mem_saturatedSets.2 hsat) hTe

lemma inv_initial {I : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) : P.Inv I (P.initial A) := by
  exact ⟨hunif, hind, by simp [initial, MultiFamily.IsUniform],
    by simp [initial, MultiFamily.IsIndep], by simp [initial], by simp [initial], by simp [initial]⟩

lemma Inv.step {I : Finset α} {st : PhaseState α} (h : P.Inv I st) :
    P.Inv I (P.step I st) := by
  by_cases hstop : P.Stopped st
  · simpa [step_of_stopped P hstop] using h
  have hstop' : st.positive.card < P.budget ∧ st.work ≠ ∅ := by
    rw [Stopped, not_or, not_le] at hstop
    exact hstop
  have hwork : st.work.Nonempty := by
    exact Finset.nonempty_iff_ne_empty.mpr hstop'.2
  have hav := activeVertices_nonempty hwork h.work_uniform
  have hpiv := isPivot_pivot hav
  have hpivpart : P.part (pivot P.part P.active st.work) = P.active :=
    (mem_activeVertices.1 hpiv.1).1
  rw [PhaseParams.step, if_neg hstop]
  dsimp only
  split_ifs with hpos
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun e he ↦ h.work_uniform e (P.cleanup_subset _ _ _ he)
    · intro e he heI
      exact h.work_indep e (P.cleanup_subset _ _ _ he) heI
    · intro e he i
      rcases Finset.mem_union.1 he with he | he
      · exact h.links_uniform e he i
      · exact taggedLink_uniform h.work_uniform hpivpart e he i
    · intro e he heI
      rcases Finset.mem_union.1 he with he | he
      · exact h.links_indep e he heI
      · exact taggedLink_isIndep h.work_indep hpos e he heI
    · exact Finset.insert_subset hpos h.positive_subset
    · exact h.negative_disjoint
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_iff.2 hstop'.1)
  · refine ⟨?_, ?_, h.links_uniform, h.links_indep, h.positive_subset, ?_, h.positive_card⟩
    · exact fun e he ↦ h.work_uniform e (P.cleanup_subset _ _ _ he)
    · intro e he heI
      exact h.work_indep e (P.cleanup_subset _ _ _ he) heI
    · rw [Finset.disjoint_insert_left]
      exact ⟨hpos, h.negative_disjoint⟩

lemma inv_iterate {I : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) (n : ℕ) : P.Inv I ((P.step I)^[n] (P.initial A)) := by
  induction n with
  | zero => exact P.inv_initial hunif hind
  | succ n ih => rw [Function.iterate_succ_apply']; exact Inv.step P ih

lemma inv_runAt {I : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) (n : ℕ) : P.Inv I (P.runAt I A n) :=
  P.inv_iterate hunif hind n

lemma runAt_work_subset {I : Finset α} {A : MultiFamily α} (n : ℕ) :
    (P.runAt I A n).work ⊆ A := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
      rw [runAt_succ]
      exact (P.step_work_subset I _).trans ih

lemma runAt_positive_mono (I : Finset α) (A : MultiFamily α) {i j : ℕ} (hij : i ≤ j) :
    (P.runAt I A i).positive ⊆ (P.runAt I A j).positive := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact (ih (by omega)).trans (by
          rw [runAt_succ]
          exact P.step_positive_mono I _)
      · rw [Nat.le_antisymm hge hij]

/-- All decisions made by a phase are recoverable from its final positive fingerprint. -/
lemma runAt_congr_of_final_positive {I I' : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) (hind' : A.IsIndep I') {i n : ℕ} (hin : i ≤ n)
    (hfinal : (P.runAt I A n).positive = (P.runAt I' A n).positive) :
    P.runAt I A i = P.runAt I' A i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hi : i ≤ n := by omega
      have hisucc : i + 1 ≤ n := by omega
      rw [runAt_succ, runAt_succ, ih hi]
      by_cases hstop : P.Stopped (P.runAt I' A i)
      · rw [P.step_of_stopped hstop, P.step_of_stopped hstop]
      have hwork : (P.runAt I' A i).work.Nonempty := by
        rw [Stopped, not_or] at hstop
        exact Finset.nonempty_iff_ne_empty.mpr hstop.2
      have hav := activeVertices_nonempty hwork (P.inv_runAt hunif hind' i).work_uniform
      let v := pivot P.part P.active (P.runAt I' A i).work
      have hviff : v ∈ I ↔ v ∈ I' := by
        constructor
        · intro hvI
          have hvnext : v ∈ (P.runAt I A (i + 1)).positive := by
            rw [runAt_succ, ih hi]
            simp [PhaseParams.step, hstop, v, hvI]
          have hvfinal : v ∈ (P.runAt I A n).positive :=
            P.runAt_positive_mono I A hisucc hvnext
          rw [hfinal] at hvfinal
          exact (P.inv_runAt hunif hind' n).positive_subset hvfinal
        · intro hvI'
          have hvnext : v ∈ (P.runAt I' A (i + 1)).positive := by
            rw [runAt_succ]
            simp [PhaseParams.step, hstop, v, hvI']
          have hvfinal : v ∈ (P.runAt I' A n).positive :=
            P.runAt_positive_mono I' A hisucc hvnext
          rw [← hfinal] at hvfinal
          exact (P.inv_runAt hunif hind n).positive_subset hvfinal
      by_cases hvI : v ∈ I
      · have hvI' := hviff.1 hvI
        simp [PhaseParams.step, hstop, v, hvI, hvI']
      · have hvI' : v ∉ I' := fun h ↦ hvI (hviff.2 h)
        simp [PhaseParams.step, hstop, v, hvI, hvI']

/-- The complete phase output depends on the input independent set only through its fingerprint. -/
theorem run_congr {I I' : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) (hind' : A.IsIndep I')
    (hpositive : (P.run I A).positive = (P.run I' A).positive) :
    P.run I A = P.run I' A := by
  exact P.runAt_congr_of_final_positive hunif hind hind' le_rfl hpositive

lemma degreeInv_runAt {I : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) (hwork : P.WorkBound A)
    (hpos : ∀ T, T.Nonempty → T ⊆ P.V → 0 < P.threshold T) (n : ℕ) :
    P.DegreeInv (P.runAt I A n) := by
  induction n with
  | zero => exact P.degreeInv_initial hpos
  | succ n ih =>
      rw [runAt_succ]
      exact DegreeInv.step P ih (P.inv_runAt hunif hind n)
        (WorkBound.mono P hwork (P.runAt_work_subset n))

/-- The saturation rule transfers every prescribed codegree bound to the output link family. -/
theorem degree_transfer {I : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) (hwork : P.WorkBound A)
    (hpos : ∀ T, T.Nonempty → T ⊆ P.V → 0 < P.threshold T) :
    ∀ T, T.Nonempty → T ⊆ P.V → (P.run I A).links.degree T ≤ P.threshold T := by
  exact (P.degreeInv_runAt hunif hind hwork hpos (A.card + 1)).links_degree

/-- Once the stopping condition holds, all later states agree with that state. -/
lemma runAt_eq_of_stopped {I : Finset α} {A : MultiFamily α} {i : ℕ}
    (h : P.Stopped (P.runAt I A i)) :
    ∀ {j}, i ≤ j → P.runAt I A j = P.runAt I A i := by
  intro j
  induction j with
  | zero =>
      intro hj
      rw [Nat.le_zero.1 hj]
  | succ j ih =>
      intro hj
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · rw [runAt_succ, ih (by omega), step_of_stopped P h]
      · rw [Nat.le_antisymm hge hj]

/-- Termination follows from strict decrease of the finite working family at every live query. -/
theorem stopped_run {I : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) : P.Stopped (P.run I A) := by
  rw [run]
  by_contra hcon
  have hnot : ∀ j ≤ A.card + 1, ¬ P.Stopped (P.runAt I A j) := by
    intro j hj hstop
    rw [P.runAt_eq_of_stopped hstop hj] at hcon
    exact hcon hstop
  have hdecrease : ∀ i ≤ A.card + 1,
      (P.runAt I A i).work.card + i ≤ A.card := by
    intro i
    induction i with
    | zero => simp [runAt, initial]
    | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hlt : (P.runAt I A (i + 1)).work.card < (P.runAt I A i).work.card := by
          rw [runAt_succ]
          exact Finset.card_lt_card
            (P.step_work_ssubset (P.inv_runAt hunif hind i).work_uniform (hnot i (by omega)))
        omega
  have := hdecrease (A.card + 1) le_rfl
  omega

/-- Structural correctness of a complete phase. -/
theorem run_correct {I : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) : P.Inv I (P.run I A) := by
  exact P.inv_runAt hunif hind (A.card + 1)

end PhaseParams

end HypergraphContainers.Asymmetric
