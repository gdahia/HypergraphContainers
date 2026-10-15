/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Probability

/-!
# The interpolating container algorithm of Campos and Samotij

This file implements and analyses the algorithm behind the container lemma that interpolates
between the cover and the hardcore container lemmas (Theorem E) of Campos and Samotij,
*Towards an optimal hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)).

Everything happens inside a finite vertex set `V`, and hypergraphs are represented by terms of type
`Finset (Finset α)`. Starting from a family `𝓗₀` and an independent set `I`, the algorithm builds
a sequence of families `𝓗ᵢ` together with fingerprints `Sᵢ ⊆ I`. At each round it looks for a set
`L ⊆ V \ Sᵢ`, independent in `𝓗ᵢ`, that the `p`-random subset `V_p` of `V` is unusually unlikely
to contain conditionally on being independent, i.e. with
`ℙ(L ⊆ V_p | V_p ∈ ℐ(𝓗ᵢ)) < (1 - δ) ^ |L| * p ^ |L|`. If `L ⊆ I` it records `L` in the
fingerprint and removes `L` from every edge; otherwise it makes `L` an edge. It stops when no such
`L` exists.

Campos and Samotij ask for `L` to be `⊆`-minimal among the admissible sets. Minimality is used
nowhere in the analysis, so the algorithm below selects an arbitrary admissible set.

## Main definitions

* `HypergraphContainers.Interpolating.Params` bundles the vertex set `V` and the probabilities
  `p` and `δ`.
* `P.Selectable 𝓗 S L` is the condition for `L` to be a legal choice at a round.
* `P.step I` is one round of the algorithm and `P.run I 𝓗₀ i` is the state after `i` rounds.
* `P.RunInv` collects the invariants that the state maintains.

## Main results

* `HypergraphContainers.exists_containers_interpolating_finset` is Theorem E in the language of
  finite families of finite sets.
-/

@[expose] public section

open Finset

namespace HypergraphContainers

namespace Interpolating

variable {α : Type*} [DecidableEq α]

/-- The parameters of the interpolating container algorithm: a finite vertex set `V`, the sampling
probability `p`, and the density `δ` controlling the size of the fingerprints. -/
structure Params (α : Type*) where
  /-- The finite vertex set. -/
  V : Finset α
  /-- The probability with which the random subset retains each vertex. -/
  p : ℝ
  /-- The density parameter. -/
  δ : ℝ

namespace Params

variable (P : Params α) {𝓗 𝓗₀ 𝓖 : Finset (Finset α)} {S L I : Finset α}

/-- The container determined by the current family: the vertices of `V` that are not loops of
`𝓗`. Every independent set of `𝓗` is contained in it. -/
def cont (𝓗 : Finset (Finset α)) : Finset α := {v ∈ P.V | {v} ∉ 𝓗}

variable {P}

@[simp]
lemma mem_cont {v : α} : v ∈ P.cont 𝓗 ↔ v ∈ P.V ∧ {v} ∉ 𝓗 := Finset.mem_filter

lemma cont_subset : P.cont 𝓗 ⊆ P.V := Finset.filter_subset ..

/-- An independent set of `𝓗` is contained in the container. -/
lemma subset_cont (h : I ∈ indep P.V 𝓗) : I ⊆ P.cont 𝓗 := fun _v hv ↦
  mem_cont.2 ⟨(mem_indep.1 h).1 hv, fun hloop ↦
    (mem_indep.1 h).2 _ hloop (Finset.singleton_subset_iff.2 hv)⟩

variable (P)

/-- A set that the algorithm may select at a round with state `(𝓗, S)`: it avoids the current
fingerprint, it is independent in the current family, and the `p`-random subset of `V` contains it
with conditional probability less than `(1 - δ) ^ |L| * p ^ |L|`, given that the random subset is
independent. The inequality between conditional probabilities is written multiplicatively. -/
def Selectable (𝓗 : Finset (Finset α)) (S L : Finset α) : Prop :=
  L ⊆ P.V \ S ∧ L ∈ indep P.V 𝓗 ∧
    prob P.p P.V {J ∈ indep P.V 𝓗 | L ⊆ J}
      < (1 - P.δ) ^ L.card * P.p ^ L.card * prob P.p P.V (indep P.V 𝓗)

/-- The algorithm stops when no set is selectable. -/
def Stopped (𝓗 : Finset (Finset α)) (S : Finset α) : Prop := ∀ L, ¬ P.Selectable 𝓗 S L

noncomputable instance decidableStopped (𝓗 : Finset (Finset α)) (S : Finset α) :
    Decidable (P.Stopped 𝓗 S) := Classical.dec _

/-- The set `Lᵢ` selected at a round of the algorithm; junk if the algorithm has stopped. -/
noncomputable def pivot (𝓗 : Finset (Finset α)) (S : Finset α) : Finset α :=
  Classical.epsilon fun L ↦ P.Selectable 𝓗 S L

variable {P}

lemma selectable_pivot (h : ¬ P.Stopped 𝓗 S) : P.Selectable 𝓗 S (P.pivot 𝓗 S) := by
  rw [Stopped, not_forall] at h
  obtain ⟨L, hL⟩ := h
  exact Classical.epsilon_spec ⟨L, not_not.1 hL⟩

/-- A selectable set is nonempty: the empty set contains no information, and for it the defining
inequality reads `x < x`. -/
lemma Selectable.nonempty (h : P.Selectable 𝓗 S L) : L.Nonempty := by
  rcases Finset.eq_empty_or_nonempty L with rfl | hL
  · obtain ⟨-, -, hlt⟩ := h
    rw [Finset.filter_true_of_mem fun _ _ ↦ Finset.empty_subset _] at hlt
    simp only [Finset.card_empty, pow_zero, one_mul] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact hL

lemma Selectable.subset_vertexSet (h : P.Selectable 𝓗 S L) : L ⊆ P.V :=
  h.1.trans Finset.sdiff_subset

lemma Selectable.disjoint (h : P.Selectable 𝓗 S L) : Disjoint S L :=
  Finset.disjoint_right.2 fun _x hx ↦ (Finset.mem_sdiff.1 (h.1 hx)).2

/-! ### The algorithm -/

variable (P)

/-- One round of the algorithm on input `I`; the state is the pair `(𝓗ᵢ, Sᵢ)`. If the selected set
`Lᵢ` is contained in `I`, then it joins the fingerprint and is removed from every edge; otherwise
it becomes an edge. Once the stopping condition holds the state no longer changes. -/
noncomputable def step (I : Finset α) (st : Finset (Finset α) × Finset α) :
    Finset (Finset α) × Finset α :=
  if P.Stopped st.1 st.2 then st
  else if P.pivot st.1 st.2 ⊆ I then
    (sdiffEdges (P.pivot st.1 st.2) st.1, st.2 ∪ P.pivot st.1 st.2)
  else (insert (P.pivot st.1 st.2) st.1, st.2)

/-- The state of the algorithm after `i` rounds on input `I`. -/
noncomputable def run (I : Finset α) (𝓗₀ : Finset (Finset α)) (i : ℕ) :
    Finset (Finset α) × Finset α := (P.step I)^[i] (𝓗₀, ∅)

variable {P}

@[simp]
lemma run_zero (I : Finset α) (𝓗₀ : Finset (Finset α)) : P.run I 𝓗₀ 0 = (𝓗₀, ∅) := rfl

@[simp]
lemma run_succ (I : Finset α) (𝓗₀ : Finset (Finset α)) (i : ℕ) :
    P.run I 𝓗₀ (i + 1) = P.step I (P.run I 𝓗₀ i) :=
  Function.iterate_succ_apply' _ _ _

lemma step_of_stopped {st : Finset (Finset α) × Finset α} (I : Finset α)
    (h : P.Stopped st.1 st.2) : P.step I st = st := by rw [step, ite_eq_left h]

/-- The invariants maintained by the state of the algorithm. -/
structure RunInv (P : Params α) (𝓗₀ : Finset (Finset α)) (I : Finset α)
    (st : Finset (Finset α) × Finset α) : Prop where
  /-- Every edge is a set of vertices. -/
  edges_subset : ∀ E ∈ st.1, E ⊆ P.V
  /-- The empty set is never an edge. -/
  empty_notMem : ∅ ∉ st.1
  /-- The current family covers the input family. -/
  covers : ∀ F ∈ 𝓗₀, ∃ E ∈ st.1, E ⊆ F
  /-- Every edge avoids the fingerprint. -/
  disjoint_fing : ∀ E ∈ st.1, Disjoint E st.2
  /-- The fingerprint is contained in the input set. -/
  fing_subset : st.2 ⊆ I
  /-- The input set is independent in the current family. -/
  indep_input : I ∈ indep P.V st.1
  /-- Every vertex of the fingerprint costs a factor of `1 - δ` in the probability that the
  `p`-random subset of `V` is independent. -/
  prob_le : prob P.p P.V (indep P.V st.1) ≤ (1 - P.δ) ^ st.2.card

namespace RunInv

variable {st : Finset (Finset α) × Finset α}

/-- **The invariants are preserved by a round of the algorithm.** -/
lemma step (hp₀ : 0 < P.p) (hpδ : P.p ≤ P.δ) (hδ : P.δ < 1) (h : P.RunInv 𝓗₀ I st) :
    P.RunInv 𝓗₀ I (P.step I st) := by
  have hp₁ : P.p < 1 := hpδ.trans_lt hδ
  by_cases hstop : P.Stopped st.1 st.2
  · rwa [step_of_stopped I hstop]
  have hsel := selectable_pivot hstop
  set L := P.pivot st.1 st.2 with hLdef
  obtain ⟨hLVS, hLindep, hLprob⟩ := hsel
  have hLV : L ⊆ P.V := hLVS.trans Finset.sdiff_subset
  have hLne : L.Nonempty := Params.Selectable.nonempty ⟨hLVS, hLindep, hLprob⟩
  have hLdisj : Disjoint st.2 L := Params.Selectable.disjoint ⟨hLVS, hLindep, hLprob⟩
  rw [Params.step, ite_eq_right hstop]
  by_cases hLI : L ⊆ I
  · rw [ite_eq_left hLI]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro F hF
      obtain ⟨E, hE, rfl⟩ := mem_sdiffEdges.1 hF
      exact Finset.sdiff_subset.trans (h.edges_subset E hE)
    · intro hmem
      obtain ⟨E, hE, hEL⟩ := mem_sdiffEdges.1 hmem
      exact (mem_indep.1 hLindep).2 E hE (Finset.sdiff_eq_empty_iff_subset.1 hEL)
    · intro F hF
      obtain ⟨E, hE, hEF⟩ := h.covers F hF
      exact ⟨E \ L, mem_sdiffEdges.2 ⟨E, hE, rfl⟩, Finset.sdiff_subset.trans hEF⟩
    · rintro F hF
      obtain ⟨E, hE, rfl⟩ := mem_sdiffEdges.1 hF
      exact Finset.disjoint_union_right.2
        ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset (h.disjoint_fing E hE),
          Finset.sdiff_disjoint⟩
    · exact Finset.union_subset h.fing_subset hLI
    · refine (mem_indep_sdiffEdges hLV).2 ⟨(mem_indep.1 h.indep_input).1, ?_⟩
      rw [Finset.union_eq_left.2 hLI]
      exact h.indep_input
    · have hcard : (st.2 ∪ L).card = st.2.card + L.card :=
        Finset.card_union_of_disjoint hLdisj
      rw [hcard, pow_add]
      refine le_of_mul_le_mul_left ?_ (pow_pos hp₀ L.card)
      calc P.p ^ L.card * prob P.p P.V (indep P.V (sdiffEdges L st.1))
          = prob P.p P.V {J ∈ indep P.V st.1 | L ⊆ J} :=
            (prob_indep_sdiffEdges hLV P.p st.1).symm
        _ ≤ (1 - P.δ) ^ L.card * P.p ^ L.card * prob P.p P.V (indep P.V st.1) := hLprob.le
        _ ≤ (1 - P.δ) ^ L.card * P.p ^ L.card * (1 - P.δ) ^ st.2.card :=
            mul_le_mul_of_nonneg_left h.prob_le
              (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hp₀.le _))
        _ = P.p ^ L.card * ((1 - P.δ) ^ st.2.card * (1 - P.δ) ^ L.card) := by ring
  · rw [ite_eq_right hLI]
    refine ⟨?_, ?_, ?_, ?_, h.fing_subset, ?_, ?_⟩
    · intro F hF
      rcases Finset.mem_insert.1 hF with rfl | hF
      exacts [hLV, h.edges_subset F hF]
    · intro hmem
      rcases Finset.mem_insert.1 hmem with hL | hmem
      exacts [hLne.ne_empty hL.symm, h.empty_notMem hmem]
    · intro F hF
      obtain ⟨E, hE, hEF⟩ := h.covers F hF
      exact ⟨E, Finset.mem_insert_of_mem hE, hEF⟩
    · intro F hF
      rcases Finset.mem_insert.1 hF with rfl | hF
      exacts [hLdisj.symm, h.disjoint_fing F hF]
    · refine mem_indep.2 ⟨(mem_indep.1 h.indep_input).1, fun E hE ↦ ?_⟩
      rcases Finset.mem_insert.1 hE with rfl | hE
      exacts [hLI, (mem_indep.1 h.indep_input).2 E hE]
    · refine le_trans (prob_mono hp₀.le hp₁.le (indep_subset_indep ?_)) h.prob_le
      exact fun E hE ↦ ⟨E, Finset.mem_insert_of_mem hE, Finset.Subset.refl E⟩

end RunInv

/-- The initial state satisfies the invariants. -/
lemma runInv_init (hsub : ∀ E ∈ 𝓗₀, E ⊆ P.V) (hp₀ : 0 < P.p) (hp₁ : P.p < 1)
    (hI : I ∈ indep P.V 𝓗₀) : P.RunInv 𝓗₀ I (𝓗₀, ∅) := by
  refine ⟨hsub, fun hmem ↦ (mem_indep.1 hI).2 ∅ hmem (Finset.empty_subset I),
    fun F hF ↦ ⟨F, hF, Finset.Subset.refl F⟩, fun E _ ↦ Finset.disjoint_empty_right E,
    Finset.empty_subset I, hI, ?_⟩
  simpa using (prob_mono hp₀.le hp₁.le indep_subset_powerset).trans (prob_powerset P.p P.V).le

/-- The invariants hold throughout the run. -/
lemma runInv_run (hp₀ : 0 < P.p) (hpδ : P.p ≤ P.δ) (hδ : P.δ < 1)
    (hbase : P.RunInv 𝓗₀ I (𝓗₀, ∅)) (i : ℕ) : P.RunInv 𝓗₀ I (P.run I 𝓗₀ i) := by
  induction i with
  | zero => exact hbase
  | succ i ih => rw [run_succ]; exact ih.step hp₀ hpδ hδ

/-! ### Termination -/

variable (P)

/-- The sets that the algorithm might still select at the state `(𝓗, S)`. Every round deletes the
selected set from this family, which therefore measures the progress of the algorithm. -/
def cand (𝓗 : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  {L ∈ P.V.powerset | L ⊆ P.V \ S ∧ L ∈ indep P.V 𝓗}

variable {P}

@[simp]
lemma mem_cand : L ∈ P.cand 𝓗 S ↔ L ⊆ P.V \ S ∧ L ∈ indep P.V 𝓗 := by
  rw [cand, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨h.1.trans Finset.sdiff_subset, h⟩⟩

lemma cand_subset_powerset : P.cand 𝓗 S ⊆ P.V.powerset := Finset.filter_subset ..

variable {st : Finset (Finset α) × Finset α}

/-- **Termination.** A round that does not stop strictly shrinks the family of candidates: the
selected set is a candidate before the round and not after it. -/
lemma cand_ssubset_step (I : Finset α) (hstop : ¬ P.Stopped st.1 st.2) :
    P.cand (P.step I st).1 (P.step I st).2 ⊂ P.cand st.1 st.2 := by
  have hsel := selectable_pivot hstop
  set L := P.pivot st.1 st.2 with hLdef
  have hLne : L.Nonempty := hsel.nonempty
  obtain ⟨hLVS, hLindep, -⟩ := hsel
  rw [Params.step, ite_eq_right hstop]
  by_cases hLI : L ⊆ I
  · rw [ite_eq_left hLI]
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨L, mem_cand.2 ⟨hLVS, hLindep⟩, ?_⟩
    · rintro K hK
      obtain ⟨hKVS, hKindep⟩ := mem_cand.1 hK
      exact mem_cand.2 ⟨hKVS.trans (Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left),
        indep_subset_indep (fun E hE ↦ exists_subset_mem_sdiffEdges hE) hKindep⟩
    · intro hmem
      obtain ⟨v, hv⟩ := hLne
      exact (Finset.mem_sdiff.1 ((mem_cand.1 hmem).1 hv)).2 (Finset.mem_union_right _ hv)
  · rw [ite_eq_right hLI]
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨L, mem_cand.2 ⟨hLVS, hLindep⟩, ?_⟩
    · rintro K hK
      obtain ⟨hKVS, hKindep⟩ := mem_cand.1 hK
      exact mem_cand.2 ⟨hKVS, indep_subset_indep
        (fun E hE ↦ ⟨E, Finset.mem_insert_of_mem hE, Finset.Subset.refl E⟩) hKindep⟩
    · intro hmem
      exact (mem_indep.1 (mem_cand.1 hmem).2).2 L (Finset.mem_insert_self L st.1)
        (Finset.Subset.refl L)

/-- Once the stopping condition holds the state no longer changes. -/
lemma run_eq_of_stopped {i : ℕ} (h : P.Stopped (P.run I 𝓗₀ i).1 (P.run I 𝓗₀ i).2) :
    ∀ {j}, i ≤ j → P.run I 𝓗₀ j = P.run I 𝓗₀ i := by
  intro j
  induction j with
  | zero => intro hj; rw [Nat.le_zero.1 hj]
  | succ j ih =>
    intro hj
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · rw [run_succ, ih (by omega), step_of_stopped I h]
    · rw [Nat.le_antisymm hge hj]

/-- The fingerprint only grows. -/
lemma fing_mono (I : Finset α) (𝓗₀ : Finset (Finset α)) {i j : ℕ} (hij : i ≤ j) :
    (P.run I 𝓗₀ i).2 ⊆ (P.run I 𝓗₀ j).2 := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · refine (ih (by omega)).trans ?_
      rw [run_succ, Params.step]
      split
      · exact Finset.Subset.refl _
      · split
        · exact Finset.subset_union_left
        · exact Finset.Subset.refl _
    · rw [Nat.le_antisymm hge hij]

/-- **The algorithm stops after at most `2 ^ |V| + 1` rounds.** -/
lemma stopped_run (I : Finset α) (𝓗₀ : Finset (Finset α)) :
    P.Stopped (P.run I 𝓗₀ (P.V.powerset.card + 1)).1
      (P.run I 𝓗₀ (P.V.powerset.card + 1)).2 := by
  by_contra hcon
  have hnot : ∀ j ≤ P.V.powerset.card + 1,
      ¬ P.Stopped (P.run I 𝓗₀ j).1 (P.run I 𝓗₀ j).2 := by
    intro j hj hstop
    rw [run_eq_of_stopped hstop hj] at hcon
    exact hcon hstop
  have hshrink : ∀ i ≤ P.V.powerset.card + 1,
      (P.cand (P.run I 𝓗₀ i).1 (P.run I 𝓗₀ i).2).card + i ≤ (P.cand 𝓗₀ ∅).card := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hlt := Finset.card_lt_card (cand_ssubset_step (st := P.run I 𝓗₀ i) I
        (hnot i (by omega)))
      rw [← run_succ] at hlt
      have := ih (by omega)
      omega
  have h₁ := hshrink _ le_rfl
  have h₂ : (P.cand 𝓗₀ ∅).card ≤ P.V.powerset.card :=
    Finset.card_le_card cand_subset_powerset
  omega

/-- **The container depends on the input only through the fingerprint.** -/
lemma run_congr (hp₀ : 0 < P.p) (hpδ : P.p ≤ P.δ) (hδ : P.δ < 1) {I' : Finset α}
    (hbase : P.RunInv 𝓗₀ I (𝓗₀, ∅)) (hbase' : P.RunInv 𝓗₀ I' (𝓗₀, ∅))
    (hS : (P.run I 𝓗₀ (P.V.powerset.card + 1)).2
      = (P.run I' 𝓗₀ (P.V.powerset.card + 1)).2) (i : ℕ) :
    P.run I 𝓗₀ i = P.run I' 𝓗₀ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run_succ, run_succ, ih]
    by_cases hstop : P.Stopped (P.run I' 𝓗₀ i).1 (P.run I' 𝓗₀ i).2
    · rw [step_of_stopped I hstop, step_of_stopped I' hstop]
    have hlt : i < P.V.powerset.card + 1 := by
      by_contra hge
      rw [run_eq_of_stopped (stopped_run I' 𝓗₀) (by omega)] at hstop
      exact hstop (stopped_run I' 𝓗₀)
    have hiff : P.pivot (P.run I' 𝓗₀ i).1 (P.run I' 𝓗₀ i).2 ⊆ I ↔
        P.pivot (P.run I' 𝓗₀ i).1 (P.run I' 𝓗₀ i).2 ⊆ I' := by
      constructor
      · intro hLI
        have hmem : P.pivot (P.run I' 𝓗₀ i).1 (P.run I' 𝓗₀ i).2 ⊆ (P.run I 𝓗₀ (i + 1)).2 := by
          rw [run_succ, ih, Params.step, ite_eq_right hstop, ite_eq_left hLI]
          exact Finset.subset_union_right
        exact ((hmem.trans (fing_mono I 𝓗₀ (by omega : i + 1 ≤ P.V.powerset.card + 1))).trans
          hS.subset).trans (runInv_run hp₀ hpδ hδ hbase' _).fing_subset
      · intro hLI
        have hmem : P.pivot (P.run I' 𝓗₀ i).1 (P.run I' 𝓗₀ i).2 ⊆ (P.run I' 𝓗₀ (i + 1)).2 := by
          rw [run_succ, Params.step, ite_eq_right hstop, ite_eq_left hLI]
          exact Finset.subset_union_right
        exact ((hmem.trans (fing_mono I' 𝓗₀ (by omega : i + 1 ≤ P.V.powerset.card + 1))).trans
          hS.symm.subset).trans (runInv_run hp₀ hpδ hδ hbase _).fing_subset
    rw [Params.step, Params.step, ite_eq_right hstop, ite_eq_right hstop]
    simp only [hiff]

/-! ### The cover produced by the algorithm -/

variable (P)

/-- The cover produced by the algorithm: the edges of the final family that are contained in the
container. It is the induced subhypergraph `𝓗[C]`. -/
def coverOf (𝓗 : Finset (Finset α)) : Finset (Finset α) := {E ∈ 𝓗 | E ⊆ P.cont 𝓗}

variable {P}

@[simp]
lemma mem_coverOf {E : Finset α} : E ∈ P.coverOf 𝓗 ↔ E ∈ 𝓗 ∧ E ⊆ P.cont 𝓗 := Finset.mem_filter

/-- The independent sets of the cover, on the vertex set `C \ S`, are exactly the independent sets
of the family that avoid `S`. -/
lemma indep_coverOf (𝓗 : Finset (Finset α)) (S : Finset α) :
    indep (P.cont 𝓗 \ S) (P.coverOf 𝓗) = {K ∈ indep P.V 𝓗 | K ⊆ P.cont 𝓗 \ S} := by
  ext K
  simp only [Finset.mem_filter, mem_indep, mem_coverOf]
  exact ⟨fun ⟨hKCS, hK⟩ ↦ ⟨⟨hKCS.trans (Finset.sdiff_subset.trans cont_subset),
    fun E hE hEK ↦ hK E ⟨hE, hEK.trans (hKCS.trans Finset.sdiff_subset)⟩ hEK⟩, hKCS⟩,
    fun ⟨⟨_, hK⟩, hKCS⟩ ↦ ⟨hKCS, fun E hE hEK ↦ hK E hE.1 hEK⟩⟩

namespace RunInv

variable {st : Finset (Finset α) × Finset α} {E K : Finset α}

/-- Every edge of the cover lies in the container and avoids the fingerprint. -/
lemma coverOf_subset (h : P.RunInv 𝓗₀ I st) (hE : E ∈ P.coverOf st.1) :
    E ⊆ P.cont st.1 \ st.2 :=
  Finset.subset_sdiff.2 ⟨(mem_coverOf.1 hE).2, h.disjoint_fing E (mem_coverOf.1 hE).1⟩

/-- Every edge of the cover has at least two vertices: it is nonempty, and a loop would have been
removed from the container. -/
lemma two_le_card_of_mem_coverOf (h : P.RunInv 𝓗₀ I st) (hE : E ∈ P.coverOf st.1) :
    2 ≤ E.card := by
  obtain ⟨hE𝓗, hEC⟩ := mem_coverOf.1 hE
  by_contra hcard
  rcases Nat.eq_zero_or_pos E.card with h₀ | h₀
  · exact h.empty_notMem (Finset.card_eq_zero.1 h₀ ▸ hE𝓗)
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (by omega) h₀)
    exact (mem_cont.1 (hEC (Finset.mem_singleton_self v))).2 hE𝓗

/-- The cover covers the part of the input family that lies inside the container. -/
lemma exists_mem_coverOf (h : P.RunInv 𝓗₀ I st) {F : Finset α} (hF : F ∈ 𝓗₀)
    (hFC : F ⊆ P.cont st.1) : ∃ E ∈ P.coverOf st.1, E ⊆ F := by
  obtain ⟨E, hE, hEF⟩ := h.covers F hF
  exact ⟨E, mem_coverOf.2 ⟨hE, hEF.trans hFC⟩, hEF⟩

/-- Independence in the current family is insensitive to the fingerprint, since no edge meets
it. -/
lemma mem_indep_iff_sdiff (h : P.RunInv 𝓗₀ I st) (hK : K ⊆ P.V) :
    K ∈ indep P.V st.1 ↔ K \ st.2 ∈ indep P.V st.1 := by
  refine ⟨fun hmem ↦ mem_indep.2 ⟨Finset.sdiff_subset.trans hK, fun E hE hEK ↦
    (mem_indep.1 hmem).2 E hE (hEK.trans Finset.sdiff_subset)⟩, fun hmem ↦
    mem_indep.2 ⟨hK, fun E hE hEK ↦ (mem_indep.1 hmem).2 E hE ?_⟩⟩
  exact Finset.subset_sdiff.2 ⟨hEK, h.disjoint_fing E hE⟩

/-- **Transferring probabilities to the vertex set of the cover.** Sampling from `V` and from
`C \ S` give the same probabilities, up to the factor recording that the vertices outside the
container were not sampled: outside the container every vertex is a loop, and inside it the
fingerprint meets no edge. -/
lemma prob_eq_prob_cont (h : P.RunInv 𝓗₀ I st) {𝓐 : Finset (Finset α)}
    (h𝓐sub : 𝓐 ⊆ indep P.V st.1) (h𝓐free : ∀ J ⊆ P.V, (J ∈ 𝓐 ↔ J \ st.2 ∈ 𝓐)) (p : ℝ) :
    prob p P.V 𝓐 = (1 - p) ^ (P.V \ P.cont st.1).card
      * prob p (P.cont st.1 \ st.2) {K ∈ 𝓐 | K ⊆ P.cont st.1 \ st.2} := by
  have h𝓐C : ∀ J ∈ 𝓐, J ⊆ P.cont st.1 := fun J hJ ↦ subset_cont (h𝓐sub hJ)
  rw [prob_eq_pow_mul_prob cont_subset h𝓐C p]
  refine congrArg _ (prob_eq_prob_sdiff (h.fing_subset.trans (subset_cont h.indep_input)) h𝓐C
    (fun J hJ ↦ h𝓐free J (hJ.trans cont_subset)) p)

/-- The fingerprint is small: `δ|S| ≤ p|V|`. -/
lemma fing_card_le (hp₀ : 0 < P.p) (hpδ : P.p ≤ P.δ) (hδ : P.δ < 1)
    (h : P.RunInv 𝓗₀ I st) : P.δ * st.2.card ≤ P.p * P.V.card :=
  le_of_pow_le_pow hp₀ hpδ hδ
    ((pow_card_le_prob_indep hp₀ (hpδ.trans_lt hδ) h.empty_notMem P.V).trans h.prob_le)

/-- **The defining property of the cover.** Once the algorithm has stopped, every independent set
`L` of the cover is contained in the `p`-random subset of `C \ S` with conditional probability at
least `(1 - δ) ^ |L| * p ^ |L|`, given that the random subset is independent. -/
lemma prob_le_prob_of_stopped (hp₁ : P.p < 1) (h : P.RunInv 𝓗₀ I st)
    (hstop : P.Stopped st.1 st.2) {L : Finset α}
    (hL : L ∈ indep (P.cont st.1 \ st.2) (P.coverOf st.1)) :
    (1 - P.δ) ^ L.card * P.p ^ L.card
        * prob P.p (P.cont st.1 \ st.2) (indep (P.cont st.1 \ st.2) (P.coverOf st.1))
      ≤ prob P.p (P.cont st.1 \ st.2)
          {J ∈ indep (P.cont st.1 \ st.2) (P.coverOf st.1) | L ⊆ J} := by
  rw [indep_coverOf st.1 st.2, Finset.mem_filter] at hL
  obtain ⟨hLindep, hLCS⟩ := hL
  have hLS : Disjoint L st.2 := (Finset.subset_sdiff.1 hLCS).2
  have hLVS : L ⊆ P.V \ st.2 := Finset.subset_sdiff.2 ⟨(mem_indep.1 hLindep).1, hLS⟩
  -- The stopping condition, on the vertex set `V`.
  have hmain : (1 - P.δ) ^ L.card * P.p ^ L.card * prob P.p P.V (indep P.V st.1)
      ≤ prob P.p P.V {J ∈ indep P.V st.1 | L ⊆ J} := by
    by_contra hlt
    exact hstop L ⟨hLVS, hLindep, not_le.1 hlt⟩
  -- Transfer both sides to the vertex set `C \ S`.
  have hfree : ∀ J ⊆ P.V, (J ∈ indep P.V st.1 ↔ J \ st.2 ∈ indep P.V st.1) :=
    fun J hJ ↦ h.mem_indep_iff_sdiff hJ
  have hfreeL : ∀ J ⊆ P.V, (J ∈ {J ∈ indep P.V st.1 | L ⊆ J}
      ↔ J \ st.2 ∈ {J ∈ indep P.V st.1 | L ⊆ J}) := by
    intro J hJ
    simp only [Finset.mem_filter, ← hfree J hJ]
    exact ⟨fun h' ↦ ⟨h'.1, Finset.subset_sdiff.2 ⟨h'.2, hLS⟩⟩,
      fun h' ↦ ⟨h'.1, h'.2.trans Finset.sdiff_subset⟩⟩
  rw [h.prob_eq_prob_cont Finset.Subset.rfl hfree P.p,
    h.prob_eq_prob_cont (Finset.filter_subset _ _) hfreeL P.p] at hmain
  have hnum : {K ∈ {J ∈ indep P.V st.1 | L ⊆ J} | K ⊆ P.cont st.1 \ st.2}
      = {J ∈ indep (P.cont st.1 \ st.2) (P.coverOf st.1) | L ⊆ J} := by
    rw [indep_coverOf st.1 st.2]
    ext K
    simp only [Finset.mem_filter]
    tauto
  rw [hnum, ← indep_coverOf st.1 st.2] at hmain
  have hc : (0 : ℝ) < (1 - P.p) ^ (P.V \ P.cont st.1).card := by positivity
  refine le_of_mul_le_mul_left ?_ hc
  calc (1 - P.p) ^ (P.V \ P.cont st.1).card * ((1 - P.δ) ^ L.card * P.p ^ L.card
        * prob P.p (P.cont st.1 \ st.2) (indep (P.cont st.1 \ st.2) (P.coverOf st.1)))
      = (1 - P.δ) ^ L.card * P.p ^ L.card * ((1 - P.p) ^ (P.V \ P.cont st.1).card
        * prob P.p (P.cont st.1 \ st.2) (indep (P.cont st.1 \ st.2) (P.coverOf st.1))) := by ring
    _ ≤ _ := hmain

end RunInv

end Params

end Interpolating

/-! ### The container lemma for finite set families -/

open Interpolating Interpolating.Params in
/-- **The interpolating container lemma**, in the language of finite families of finite sets
(Theorem E). For a family `𝓗₀` on a finite vertex set `V` and reals `0 < p ≤ δ < 1`, the sets
containing no member of `𝓗₀` admit fingerprints `S` with `δ|S| ≤ p|V|` whose containers `C` carry
a family `𝓖` on `C \ S`, all of whose members have at least two elements, that covers the part of
`𝓗₀` inside `C` and for which the `p`-random subset of `C \ S` contains any given independent set
`L` of `𝓖` with conditional probability at least `(1 - δ) ^ |L| * p ^ |L|`, conditionally on being
independent. The conditional probabilities are written multiplicatively. -/
theorem exists_containers_interpolating_finset {α : Type*} [DecidableEq α] {V : Finset α}
    {𝓗₀ : Finset (Finset α)} {p δ : ℝ} (hsub : ∀ E ∈ 𝓗₀, E ⊆ V)
    (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Finset (Finset α)) (g f : Finset α → Finset α),
      (∀ I ⊆ V, (∀ E ∈ 𝓗₀, ¬ E ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V ∧ f S ⊆ V ∧ δ * S.card ≤ p * V.card ∧
        ∃ 𝓖 : Finset (Finset α), (∀ E ∈ 𝓖, E ⊆ f S \ S) ∧ (∀ E ∈ 𝓖, 2 ≤ E.card) ∧
          (∀ F ∈ 𝓗₀, F ⊆ f S → ∃ E ∈ 𝓖, E ⊆ F) ∧
          ∀ L ∈ indep (f S \ S) 𝓖,
            (1 - δ) ^ L.card * p ^ L.card * prob p (f S \ S) (indep (f S \ S) 𝓖)
              ≤ prob p (f S \ S) {J ∈ indep (f S \ S) 𝓖 | L ⊆ J} := by
  classical
  have hp₁ : p < 1 := hpδ.trans_lt hδ
  obtain ⟨P, rfl, rfl, rfl⟩ : ∃ P : Params α, P.V = V ∧ P.p = p ∧ P.δ = δ :=
    ⟨⟨V, p, δ⟩, rfl, rfl, rfl⟩
  set N := P.V.powerset.card + 1 with hN
  set Ind : Finset (Finset α) := indep P.V 𝓗₀ with hIndDef
  set g : Finset α → Finset α := fun I ↦ (P.run I 𝓗₀ N).2 with hg
  set f : Finset α → Finset α :=
    fun S ↦ if h : ∃ I ∈ Ind, g I = S then P.cont (P.run h.choose 𝓗₀ N).1 else ∅ with hf
  have hfval : ∀ (S : Finset α) (h : ∃ I ∈ Ind, g I = S),
      f S = P.cont (P.run h.choose 𝓗₀ N).1 := fun _ h ↦ dite_eq_left h
  have hbase : ∀ I ∈ Ind, P.RunInv 𝓗₀ I (𝓗₀, ∅) := fun I hI ↦ runInv_init hsub hp₀ hp₁ hI
  refine ⟨Ind.image g, g, f, ?_, ?_⟩
  · intro I hIV hIind
    have hI : I ∈ Ind := mem_indep.2 ⟨hIV, hIind⟩
    have hex : ∃ I' ∈ Ind, g I' = g I := ⟨I, hI, rfl⟩
    refine ⟨Finset.mem_image_of_mem g hI,
      (runInv_run hp₀ hpδ hδ (hbase I hI) N).fing_subset, ?_⟩
    rw [hfval _ hex, ← run_congr hp₀ hpδ hδ (hbase I hI) (hbase _ hex.choose_spec.1)
      hex.choose_spec.2.symm N]
    exact subset_cont (runInv_run hp₀ hpδ hδ (hbase I hI) N).indep_input
  · intro S hS
    obtain ⟨I₀, hI₀, hI₀S⟩ := Finset.mem_image.1 hS
    have hex : ∃ I ∈ Ind, g I = S := ⟨I₀, hI₀, hI₀S⟩
    -- Replace the choice made by `f` with the representative `I₀`, which does not mention `S`.
    have hrunEq : P.run hex.choose 𝓗₀ N = P.run I₀ 𝓗₀ N :=
      run_congr hp₀ hpδ hδ (hbase _ hex.choose_spec.1) (hbase I₀ hI₀)
        (hex.choose_spec.2.trans hI₀S.symm) N
    have hfS : f S = P.cont (P.run I₀ 𝓗₀ N).1 := by rw [hfval _ hex, hrunEq]
    have hSeq : S = (P.run I₀ 𝓗₀ N).2 := hI₀S.symm
    have hrun := runInv_run hp₀ hpδ hδ (hbase I₀ hI₀) N
    have hstop := stopped_run (P := P) I₀ 𝓗₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hSeq]
      exact hrun.fing_subset.trans (mem_indep.1 hI₀).1
    · rw [hfS]
      exact cont_subset
    · rw [hSeq]
      exact hrun.fing_card_le hp₀ hpδ hδ
    · rw [hfS, hSeq]
      exact ⟨P.coverOf (P.run I₀ 𝓗₀ N).1, fun E hE ↦ hrun.coverOf_subset hE,
        fun E hE ↦ hrun.two_le_card_of_mem_coverOf hE,
        fun F hF hFC ↦ hrun.exists_mem_coverOf hF hFC,
        fun L hL ↦ hrun.prob_le_prob_of_stopped hp₁ hstop hL⟩

end HypergraphContainers
