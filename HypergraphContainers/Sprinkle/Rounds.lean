/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# How many rounds are needed

The bound on the number of vertices of a surviving edge evolves by `nextk L k = k - 1 - (k - 1) / L`
from one round of sprinkling to the next. This removes at least one vertex and a `1 / L` fraction
of `k - 1`, so that `⌈L * log (r + 1)⌉ + 1` rounds bring `r` down to `0`.

## Main definitions

* `HypergraphContainers.Sprinkle.nextk L k`: the size bound after one round.

## Main statements

* `HypergraphContainers.Sprinkle.iterate_nextk_eq_zero`:
  `(nextk L)^[⌈L * log (r + 1)⌉₊ + 1] r = 0`.
-/

@[expose] public section

namespace HypergraphContainers.Sprinkle

/-- The bound on the number of vertices of a surviving edge after one round. -/
def nextk (L k : ℕ) : ℕ := k - 1 - (k - 1) / L

lemma nextk_lt {L k : ℕ} (hk : 1 ≤ k) : nextk L k < k := by
  grind [nextk]

/-- The number of vertices removed in one round. -/
lemma sub_nextk {L k : ℕ} (hk : 1 ≤ k) : k - nextk L k = 1 + (k - 1) / L := by
  have := Nat.div_le_self (k - 1) L
  grind [nextk]

/-- One round multiplies `k - 1` by at most `1 - 1 / L`. -/
lemma nextk_sub_one_le {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    ((nextk L k - 1 : ℕ) : ℝ) ≤ (k - 1 : ℕ) * (1 - 1 / L) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hdiv : ((k - 1 : ℕ) : ℝ) < ((k - 1) / L + 1 : ℕ) * L := by
    exact_mod_cast (Nat.lt_div_mul_add (a := k - 1) (by omega : 0 < L)).trans_eq (by ring)
  rw [mul_one_sub, mul_one_div, nextk]
  generalize (k - 1) / L = d at hdiv ⊢
  rcases le_or_gt (d + 1) (k - 1) with h | h
  · rw [Nat.cast_sub (by omega : 1 ≤ k - 1 - d), Nat.cast_sub (by omega : d ≤ k - 1)]
    push_cast at hdiv ⊢
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < L)).2 hdiv
    linarith
  · rw [(by omega : k - 1 - d - 1 = 0), Nat.cast_zero, sub_nonneg]
    exact div_le_self (by positivity) hL'

/-- After `i` rounds the size bound minus one has shrunk by a factor `(1 - 1 / L) ^ i`. -/
lemma iterate_nextk_sub_one_le {L : ℕ} (hL : 1 ≤ L) (r i : ℕ) :
    (((nextk L)^[i] r - 1 : ℕ) : ℝ) ≤ (r - 1 : ℕ) * (1 - 1 / L) ^ i := by
  have : (0 : ℝ) ≤ 1 - 1 / L := sub_nonneg.2 (div_le_self zero_le_one (by exact_mod_cast hL))
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    grw [nextk_sub_one_le hL, ih]

/-- `(1 - 1 / L) ^ s ≤ 1 / (r + 1)` as soon as `L * log (r + 1) ≤ s`. -/
lemma one_sub_one_div_pow_le {L : ℕ} (hL : 1 ≤ L) (r : ℕ) :
    (1 - 1 / L : ℝ) ^ ⌈(L : ℝ) * Real.log (r + 1)⌉₊ ≤ 1 / (r + 1) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have : (0 : ℝ) ≤ 1 - 1 / L := sub_nonneg.2 (div_le_self zero_le_one (by exact_mod_cast hL))
  have hs : Real.log (r + 1) ≤ ⌈(L : ℝ) * Real.log (r + 1)⌉₊ / L := by
    rw [le_div_iff₀' hL']
    exact Nat.le_ceil _
  calc (1 - 1 / L : ℝ) ^ ⌈(L : ℝ) * Real.log (r + 1)⌉₊
      ≤ Real.exp (-(1 / L)) ^ ⌈(L : ℝ) * Real.log (r + 1)⌉₊ := by
        gcongr
        linarith [Real.add_one_le_exp (-(1 / L : ℝ))]
    _ = Real.exp (-(⌈(L : ℝ) * Real.log (r + 1)⌉₊ / L)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ Real.exp (-Real.log (r + 1)) := by gcongr
    _ = 1 / (r + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- **The process terminates.** After `⌈L * log (r + 1)⌉₊ + 1` rounds the size bound is `0`. -/
theorem iterate_nextk_eq_zero {L : ℕ} (hL : 1 ≤ L) (r : ℕ) :
    (nextk L)^[⌈(L : ℝ) * Real.log (r + 1)⌉₊ + 1] r = 0 := by
  have hlt : (((nextk L)^[⌈(L : ℝ) * Real.log (r + 1)⌉₊] r - 1 : ℕ) : ℝ) < 1 := by
    grw [iterate_nextk_sub_one_le hL, one_sub_one_div_pow_le hL,
      (by exact_mod_cast Nat.sub_le r 1 : ((r - 1 : ℕ) : ℝ) ≤ r), mul_one_div,
      div_lt_one (by positivity)]
    linarith
  rw [Function.iterate_succ_apply', nextk]
  simp [Nat.cast_lt_one.1 hlt]

end HypergraphContainers.Sprinkle
