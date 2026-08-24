# Refactor 2 — one `Interrogation` abstraction for both algorithms' runs

**Value:** high (removes ~200 lines of duplication and the whole `SameData` congruence block).
**Risk:** medium (touches proved code in `Round.lean` and `Algorithm.lean`).
**Effort:** ~120 lines of new code, ~200 deleted, plus a mechanical rewrite of `Round.lean`'s
determinacy section.

## The duplication

Both algorithms are the same kind of process: a state machine whose *only* dependence on the
independent set `I` is a yes/no answer to "is the currently probed set contained in `I`?", and
whose determinacy proof is "any set that got a `yes` sits inside the recorded answers, which sit
inside `I` *and* inside `I'`, so both runs answer the same way".

| | `Algorithm.lean` | `Asymmetric/Round.lean` |
|---|---|---|
| state | `Finset (Finset α) × Finset α` | `RState α` (`:37`) |
| probe | `(P.pivot st.1).2` (`:115`) | `Ω.pick st` (`:151`) |
| stop | `P.Stopped st.1` (`:100`) | `Ω.Stop st` (`:199`) |
| step | `:538` | `:182` |
| recorded answers | `st.2` | `st.S` |
| run | `(P.step I)^[i]` (`:545`) | fuel recursion (`:203`) |
| answers grow | `fing_mono` (`:720`) | `run_S_mono` (`:1096`) |
| stopped is fixed | `run_eq_of_stopped` (`:706`) | built into `run` |
| determinacy | `run_congr` (`:763`) | `run_congr` (`:1108`) |

The two `run_congr` proofs are the same 30 lines twice, with different names.

Worse, `Round` bundles `I` *into the state-machine data* (`Round.lean:70–92`, field `I` at
`:73`). That is why determinacy needs `structure SameData` (`:348`) with nine fields, eleven
congruence lemmas `degA_congr … init_congr` (`:370–433`), and
`attribute [irreducible] cands pick hitEdges stepS stepW stepG stepM step` to stop `whnf` from
unfolding through them. **All of that exists only to say "these two rounds differ only in `I`".**

Inspection confirms the split is clean: of the eleven `Round` fields, only `I` and `Hit` mention
the independent set, and `Hit` (`:92`) is used *only* in `Round.Ok` (`:111`, `:113`, `:115`) and
in the counting proof `master` (`:853–872`) — never in `step`, `Stop`, `run`, or `final`.

## Target design

New file `HypergraphContainers/Interrogation.lean` (no dependency on either algorithm). The
code below is **verified**: it compiles as a standalone file against this project's
Lean/Mathlib (`lake env lean`), `run_congr` included.

```lean
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Logic.Function.Iterate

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
/-- One step against the input `I`. -/
noncomputable def step (I : Finset α) (st : σ) : σ :=
  if Q.Stop st then st else if Q.probe st ⊆ I then Q.yes st else Q.no st

/-- The state after `k` steps. -/
noncomputable def run (I : Finset α) (k : ℕ) (st : σ) : σ := (Q.step I)^[k] st

variable {Q}

lemma step_of_stop {I : Finset α} {st : σ} (h : Q.Stop st) : Q.step I st = st := by
  rw [step, if_pos h]

lemma run_of_stop {I : Finset α} {st : σ} (h : Q.Stop st) (k : ℕ) : Q.run I k st = st :=
  Function.iterate_fixed (step_of_stop h) k

variable (Q)

@[simp] lemma run_zero (I : Finset α) (st : σ) : Q.run I 0 st = st := rfl

lemma run_succ' (I : Finset α) (k : ℕ) (st : σ) :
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
  | succ k ih => intro st; rw [run_succ']; exact (Q.ans_mono_step I st).trans (ih _)

variable {Q}

/-- **Determinacy.** Two inputs that agree on the recorded answers produce the same run. -/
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
      · rw [run_succ'] at hS hS' ⊢
        rw [run_succ']
        have hyes : ∀ (J : Finset α), Q.probe st ⊆ J →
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
```

This is `Round.lean:1096–1137` and `Algorithm.lean:706–793` merged: `ans_mono_run` is
`run_S_mono`/`fing_mono`, `run_of_stop` is `run_eq_of_stopped`, and `run_congr` is both
`run_congr`s. Neither algorithm's `Stopped`-branch bookkeeping survives — it is absorbed into
`step`'s guard.

Two implementation notes learned from getting this to compile:

* `run_congr` must **not** take `[DecidableEq α]`. `step` is defined with
  `open scoped Classical in`, so the `if Q.probe st ⊆ I` uses `Classical.propDecidable`; with a
  `DecidableEq α` instance in scope, `classical` inside the proof produces a *second*, competing
  instance and the final `simp only [hiff]` leaves a goal that is not closed by `rfl`
  ("`instDecidableLE α inst✝` vs `instDecidableLE α (fun a b => Classical.propDecidable …)`").
  Dropping the instance argument makes `simp only [hiff]` close the goal outright.
* `Round.run` is fuel-guarded (`Round.lean:203`) rather than an iterate, but the two agree:
  `Ω.run k st = (guarded step)^[k] st`, because the guarded step fixes stopped states. The
  migration therefore does not change any downstream statement, only the definition.

### Optional second tier: termination

Both algorithms prove termination from a decreasing measure that is only available under an
invariant (`Round.card_step_A_lt` needs `Ω.Ok` and `Inv st`, `Round.lean:782`;
`stopped_run` needs `RunInv`, `Algorithm.lean:736`). So the generic version must be relativised:

```lean
structure Terminating (Q : Interrogation σ α) (Good : Finset α → σ → Prop) where
  measure : σ → ℕ
  good_yes : ∀ I st, Good I st → ¬ Q.Stop st → Good I (Q.yes st)
  good_no : ∀ I st, Good I st → ¬ Q.Stop st → Good I (Q.no st)
  decr : ∀ I st, Good I st → ¬ Q.Stop st → measure (Q.step I st) < measure st

lemma Terminating.stop_run (T : Q.Terminating Good) {I st} (h : Good I st) :
    ∀ k, measure st ≤ k → Q.Stop (Q.run I k st)
```

`Round.stop_run` (`:806`) becomes an instance with `measure := fun st => st.A.card`,
`Good I st := Ω.Ok ∧ Ω.Inv st`; `Algorithm.stopped_run` becomes one with
`measure := fun st => P.V.powerset.card + 1 - (upset P.V st.1).card`. The latter needs the
measure recast as a *decreasing* count rather than the current increasing-`upset` argument; that
is a real rewrite of `Algorithm.lean:736–760` and can be left out of a first pass.

## Migration of `Round.lean`

1. Split `structure Round` (`:70`) into

   ```lean
   structure RoundData (α) [DecidableEq α] (n) where
     C : Classes α n; c : Coord n; P : Finset α; b m : ℕ
     xnew : Prof n; Dold Dnew : Prof n → ℝ; G0 : Finset (Finset α)

   structure Round (α) [DecidableEq α] (n) extends RoundData α n where
     I : Finset α
     Hit : Finset α
   ```

   The nine `RoundData` fields are exactly the nine fields of `SameData` (`:348–367`) — that is
   how the split was found.

2. Move `degA`, `dcur`, `chk`, `cands`, `argmaxSet`, `pick`, `hitEdges`, `SaturatedAt`,
   `stepM`, `Stop` to `RoundData`. They already do not mention `I`; the only thing that does is
   the branch in `stepS`/`stepW`/`stepG` (`:160–175`).

3. Define, for `Ω : RoundData α n`,

   ```lean
   noncomputable def Ω.interrogation : Interrogation (RState α) α where
     probe := Ω.pick
     Stop := Ω.Stop
     yes st := ⟨st.S ∪ Ω.pick st, st.W, Ω.stepA st (st.G ∪ Ω.hitEdges st) (st.S ∪ Ω.pick st),
                st.G ∪ Ω.hitEdges st, Ω.stepM' st …⟩
     no st := ⟨st.S, st.W ∪ Ω.pick st, …⟩
     ans := RState.S
     probe_subset := fun st => subset_union_right
     ans_mono_yes := fun st => subset_union_left
     ans_mono_no := fun st => subset_rfl
   ```

   `stepM` currently reads `Ω.stepG st`/`Ω.stepS st` (`:175`), i.e. the post-branch values; in
   the split form both branches pass their own values explicitly, so `stepM'` takes them as
   arguments. This is the only genuinely fiddly edit.

4. Delete `structure SameData` and `degA_congr … init_congr` (`:348–440`), and the
   `attribute [irreducible]` line that guards them. Replace `Round.run_congr` (`:1108`) and
   `Round.final_congr` (`:1139`) by

   ```lean
   lemma final_congr {Ω : RoundData α n} {I I' A : Finset α} (hAI : A ⊆ I) (hAI' : A ⊆ I')
       (hS : (Ω.final I).S ⊆ A) (hS' : (Ω.final I').S ⊆ A) : Ω.final I = Ω.final I' :=
     Ω.interrogation.run_congr hAI hAI' _ _ hS hS'
   ```

   where `Ω.final I := Ω.interrogation.run I Ω.G0.card Ω.init`. Note that `Ω.G0.card` and
   `Ω.init` no longer need a congruence lemma: they are the *same term* on both sides.

5. `Descent`: `mkRound` (`Descent.lean:353`) becomes `mkRoundData` plus `I := D.I`,
   `Hit := D.hitOf c`. `SameDesc` (`:874`) loses every field except `I`, i.e. it disappears —
   two descents with the same data are the same term — and `descend_congr` (`:939`) becomes a
   statement about `D.descend I …` versus `D.descend I' …`. Its proof keeps its current shape
   (it is a list recursion, not an interrogation, because the branch at `Descent.lean:393` tests
   `β * |Hz| ≤ |G|`, which is input-independent given the round result), but the calls to
   `h.mkRound`, `h.beta_eq`, `h.Hz` (`:963–965`) all become `rfl` and vanish.

6. `Main.lean:300` (`hdet`) then calls the new `descend_congr` with `hsame` deleted — the
   `Dsc I` / `Dsc J` distinction collapses to a single `Dsc` applied to two inputs.

## Expected effect

* `Round.lean`: −~130 lines (`SameData` block and the two congruence lemmas), +~25.
* `Descent.lean`: −~60 lines (`SameDesc` and its ten congruence lemmas).
* `Main.lean`: −~10 lines.
* `Interrogation.lean`: +~120 lines, shared.
* `Algorithm.lean`: −~40 lines if it also migrates (`run_congr`, `run_eq_of_stopped`,
  `fing_mono`); it can migrate independently and later.

The elaboration-time win may matter too: the `irreducible` markers were introduced because
`whnf` kept unfolding `step` through the `Round` structure during `Inv.step`. With `I` out of
the data, `step` is a plain function of a `RoundData` and the branch is a single `if`.

## Verification

Do it in two commits — `Interrogation.lean` plus the `Round.lean` migration first, then
`Descent.lean`/`Main.lean` — and check after each: `lake build`, `lake lint`, `#print axioms
AsymmetricContainers.exists_asymmetric_containers`, `grep -r sorry`, `grep -r maxHeartbeats`.
