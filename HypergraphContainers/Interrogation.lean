/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Interrogations

An *interrogation* is a deterministic process that repeatedly probes a set of vertices and
branches on whether the probe is contained in an unknown input set `I`.  Both container
algorithms of this repository are interrogations: the fingerprint algorithm of
`HypergraphContainers.Params` and the round of the ordered cover descent of
`AsymmetricContainers.Round`.

The point of the abstraction is the determinacy lemma `Interrogation.run_congr`: two inputs that
both contain the answers recorded along a run, and that both have those answers as an upper
bound, produce the very same run.  This is what makes a container a function of its fingerprint.

## Main definitions

* `HypergraphContainers.Interrogation` bundles the probe, the stopping condition, the two
  successor states and the record of positive answers.
* `Interrogation.step` is one query against an input, `Interrogation.run` iterates it.

## Main results

* `Interrogation.run_congr`: determinacy of a run in terms of the recorded answers.
-/

open Finset

namespace HypergraphContainers

/-- A process that repeatedly probes a set of vertices and branches on whether the probe is
contained in the (unknown) input. -/
structure Interrogation (σ : Type*) (α : Type*) where
  /-- The set probed at a state.  Must not depend on the input. -/
  probe : σ → Finset α
  /-- The stopping condition. -/
  Stop : σ → Prop
  /-- The state after a positive answer. -/
  yes : σ → σ
  /-- The state after a negative answer. -/
  no : σ → σ
  /-- The recorded positive answers. -/
  ans : σ → Finset α
  /-- A positive answer is recorded. -/
  probe_subset : ∀ st, probe st ⊆ ans (yes st)
  /-- The record only grows. -/
  ans_mono_yes : ∀ st, ans st ⊆ ans (yes st)
  /-- The record only grows. -/
  ans_mono_no : ∀ st, ans st ⊆ ans (no st)

namespace Interrogation

variable {σ α : Type*} (Q : Interrogation σ α)

open scoped Classical in
/-- One step against the input `I`: stop, or probe and branch on the answer. -/
noncomputable def step (I : Finset α) (st : σ) : σ :=
  if Q.Stop st then st else if Q.probe st ⊆ I then Q.yes st else Q.no st

/-- The state after `k` steps against the input `I`. -/
noncomputable def run (I : Finset α) (k : ℕ) (st : σ) : σ := (Q.step I)^[k] st

variable {Q}

lemma step_of_stop {I : Finset α} {st : σ} (h : Q.Stop st) : Q.step I st = st := by
  rw [step, if_pos h]

lemma step_of_yes {I : Finset α} {st : σ} (hs : ¬ Q.Stop st) (h : Q.probe st ⊆ I) :
    Q.step I st = Q.yes st := by
  classical
  rw [step, if_neg hs, if_pos h]

lemma step_of_no {I : Finset α} {st : σ} (hs : ¬ Q.Stop st) (h : ¬ Q.probe st ⊆ I) :
    Q.step I st = Q.no st := by
  classical
  rw [step, if_neg hs, if_neg h]

lemma run_of_stop {I : Finset α} {st : σ} (h : Q.Stop st) (k : ℕ) : Q.run I k st = st :=
  Function.iterate_fixed (step_of_stop h) k

variable (Q)

@[simp] lemma run_zero (I : Finset α) (st : σ) : Q.run I 0 st = st := rfl

lemma run_succ (I : Finset α) (k : ℕ) (st : σ) :
    Q.run I (k + 1) st = Q.run I k (Q.step I st) := Function.iterate_succ_apply _ _ _

lemma ans_mono_step (I : Finset α) (st : σ) : Q.ans st ⊆ Q.ans (Q.step I st) := by
  classical
  rw [step]
  split_ifs
  · exact Subset.rfl
  · exact Q.ans_mono_yes st
  · exact Q.ans_mono_no st

lemma ans_mono_run (I : Finset α) : ∀ (k : ℕ) (st : σ), Q.ans st ⊆ Q.ans (Q.run I k st) := by
  intro k
  induction k with
  | zero => intro st; exact Subset.rfl
  | succ k ih => intro st; rw [run_succ]; exact (Q.ans_mono_step I st).trans (ih _)

variable {Q}

/-- **Determinacy**: two inputs that agree on the recorded answers produce the same run. -/
lemma run_congr {I I' A : Finset α} (hAI : A ⊆ I) (hAI' : A ⊆ I') :
    ∀ (k : ℕ) (st : σ), Q.ans (Q.run I k st) ⊆ A → Q.ans (Q.run I' k st) ⊆ A →
      Q.run I k st = Q.run I' k st := by
  classical
  intro k
  induction k with
  | zero => intro st _ _; rfl
  | succ k ih =>
      intro st hS hS'
      by_cases hs : Q.Stop st
      · rw [run_of_stop hs, run_of_stop hs]
      · rw [run_succ] at hS hS' ⊢
        rw [run_succ]
        have hyes : ∀ J : Finset α, Q.probe st ⊆ J →
            Q.probe st ⊆ Q.ans (Q.run J k (Q.step J st)) := by
          intro J hJ
          refine (Q.probe_subset st).trans ?_
          have : Q.step J st = Q.yes st := by rw [step, if_neg hs, if_pos hJ]
          rw [this]
          exact Q.ans_mono_run J k _
        have hiff : Q.probe st ⊆ I ↔ Q.probe st ⊆ I' :=
          ⟨fun h => (hyes I h).trans (hS.trans hAI'),
           fun h => (hyes I' h).trans (hS'.trans hAI)⟩
        have hstep : Q.step I st = Q.step I' st := by
          rw [step, step, if_neg hs, if_neg hs]
          simp only [hiff]
        rw [hstep] at hS ⊢
        exact ih _ hS hS'

end Interrogation

end HypergraphContainers
