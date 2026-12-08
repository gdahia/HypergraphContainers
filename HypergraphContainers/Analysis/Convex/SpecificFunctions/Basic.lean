/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Comparing logarithms of `1 - p` and `1 - δ`

Bernoulli's inequality `(1 - δ) ^ (p / δ) ≤ 1 - p` for `0 < p ≤ δ < 1` says that
`x ↦ (1 - x) ^ (1 / x)` is nonincreasing on `(0, 1)`. This file deduces a comparison of exponents.

## Main statements

* `mul_le_mul_of_mul_log_one_sub_le_mul_log_one_sub`: if `0 < p ≤ δ < 1`, `0 ≤ x` and
  `x * log (1 - p) ≤ y * log (1 - δ)`, then `δ * y ≤ p * x`.
-/

public section

/-- If `0 < p ≤ δ < 1`, `0 ≤ x` and `x * log (1 - p) ≤ y * log (1 - δ)`, then `δ * y ≤ p * x`. This
follows from Bernoulli's inequality `(1 - δ) ^ (p / δ) ≤ 1 - p`, which says that
`x ↦ (1 - x) ^ (1 / x)` is nonincreasing on `(0, 1)`. -/
lemma mul_le_mul_of_mul_log_one_sub_le_mul_log_one_sub {p δ x y : ℝ} (hp : 0 < p) (hpδ : p ≤ δ)
    (hδ : δ < 1) (hx : 0 ≤ x) (h : x * Real.log (1 - p) ≤ y * Real.log (1 - δ)) :
    δ * y ≤ p * x := by
  have hδ₀ : 0 < δ := hp.trans_le hpδ
  have hbern : (1 - δ) ^ (p / δ) ≤ 1 - p := by
    simpa [div_mul_cancel₀ _ hδ₀.ne', ← sub_eq_add_neg] using
      rpow_one_add_le_one_add_mul_self (s := -δ) (by linarith) (by positivity)
        ((div_le_one hδ₀).2 hpδ)
  have hlog : p / δ * Real.log (1 - δ) ≤ Real.log (1 - p) := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) hbern
  grw [← hlog] at h
  have hy : y ≤ x * (p / δ) := by
    rw [← mul_le_mul_right_of_neg (Real.log_neg (by linarith : 0 < 1 - δ) (by linarith))]
    linarith
  rw [mul_div_assoc', le_div_iff₀ hδ₀] at hy
  linarith
