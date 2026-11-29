/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Comparing powers of `1 - p` and `1 - δ`

Bernoulli's inequality `(1 - δ) ^ (p / δ) ≤ 1 - p` for `0 < p ≤ δ < 1` says that
`x ↦ (1 - x) ^ (1 / x)` is nonincreasing on `(0, 1)`. This file deduces a comparison of exponents.

## Main statements

* `mul_le_mul_of_one_sub_pow_le_one_sub_pow`: if `0 < p ≤ δ < 1` and
  `(1 - p) ^ n ≤ (1 - δ) ^ k`, then `δ * k ≤ p * n`.
-/

public section

/-- If `0 < p ≤ δ < 1` and `(1 - p) ^ n ≤ (1 - δ) ^ k`, then `δ * k ≤ p * n`. This follows from
Bernoulli's inequality `(1 - δ) ^ (p / δ) ≤ 1 - p`, which says that `x ↦ (1 - x) ^ (1 / x)` is
nonincreasing on `(0, 1)`. -/
lemma mul_le_mul_of_one_sub_pow_le_one_sub_pow {p δ : ℝ} {n k : ℕ} (hp : 0 < p) (hpδ : p ≤ δ)
    (hδ : δ < 1) (h : (1 - p) ^ n ≤ (1 - δ) ^ k) : δ * k ≤ p * n := by
  have hδ₀ : 0 < δ := hp.trans_le hpδ
  have hbern : (1 - δ) ^ (p / δ) ≤ 1 - p := by
    simpa [div_mul_cancel₀ _ hδ₀.ne', ← sub_eq_add_neg] using
      rpow_one_add_le_one_add_mul_self (s := -δ) (by linarith) (by positivity)
        ((div_le_one hδ₀).2 hpδ)
  have hk : (k : ℝ) ≤ p / δ * n := by
    rw [← Real.rpow_le_rpow_left_iff_of_base_lt_one (by linarith) (by linarith : 1 - δ < 1),
      Real.rpow_mul (by linarith), Real.rpow_natCast, Real.rpow_natCast]
    grw [hbern]
    exact h
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀] at hk
  linarith
