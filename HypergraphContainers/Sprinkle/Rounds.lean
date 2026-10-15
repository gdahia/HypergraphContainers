/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Sprinkle.Iterate

/-!
# How many rounds are needed

The size bound of a surviving edge evolves by `nextk L k = k - 1 - (k - 1) / L`. This file shows
that `O(L log r)` rounds bring `r` down to `0`: writing `j = k - 1`, one round replaces `j` by at
most `j (1 - 1/L)`, so after `⌈L log (r+1)⌉` rounds the bound has dropped below `1`.

## Main results

* `iterate_nextk_eq_zero` : `(nextk L)^[⌈L log (r+1)⌉ + 1] r = 0`.
-/

@[expose] public section

open Finset

namespace HypergraphContainers.Sprinkle

/-- One round multiplies `k - 1` by at most `1 - 1/L`. -/
lemma nextk_sub_one_le {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    ((nextk L k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (1 - 1 / L) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  set j := k - 1 with hj
  set d := j / L with hd
  have hnk : nextk L k - 1 = j - d - 1 := rfl
  have hdj : d ≤ j := Nat.div_le_self _ _
  have h1 : L * d + j % L = j := by rw [hd]; exact Nat.div_add_mod j L
  have h2 : j % L < L := Nat.mod_lt _ (by omega)
  have h1R : (L : ℝ) * d + ((j % L : ℕ) : ℝ) = j := by exact_mod_cast h1
  have h2R : ((j % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast h2
  have hjd : (j : ℝ) < ((d : ℝ) + 1) * L := by nlinarith [h1R, h2R]
  have hkey : (j : ℝ) / L ≤ (d : ℝ) + 1 := by
    rw [div_le_iff₀ hLR]
    linarith
  have hrhs : ((j : ℝ)) * (1 - 1 / L) = (j : ℝ) - (j : ℝ) / L := by field_simp
  rw [hnk, hrhs]
  rcases Nat.lt_or_ge j (d + 1) with h | h
  · have hz : j - d - 1 = 0 := by omega
    rw [hz]
    have hjL : (j : ℝ) / L ≤ (j : ℝ) := by
      rw [div_le_iff₀ hLR]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    push_cast
    linarith
  · have hcast : ((j - d - 1 : ℕ) : ℝ) = (j : ℝ) - (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hdj]
      push_cast
      ring
    rw [hcast]
    linarith

/-- After `i` rounds the size bound minus one has shrunk by a factor `(1 - 1/L) ^ i`. -/
lemma iterate_nextk_sub_one_le {L : ℕ} (hL : 1 ≤ L) (r : ℕ) :
    ∀ i : ℕ, (((nextk L)^[i] r - 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (1 - 1 / L) ^ i := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hbase : (0 : ℝ) ≤ 1 - 1 / L := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : (1 : ℝ) / L ≤ 1 := by
      rw [div_le_one hLR]; exact hL1
    linarith
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    calc (((nextk L ((nextk L)^[i] r) - 1 : ℕ)) : ℝ)
        ≤ ((((nextk L)^[i] r - 1 : ℕ)) : ℝ) * (1 - 1 / L) := nextk_sub_one_le hL _
      _ ≤ ((r - 1 : ℕ) : ℝ) * (1 - 1 / L) ^ i * (1 - 1 / L) :=
          mul_le_mul_of_nonneg_right ih hbase
      _ = ((r - 1 : ℕ) : ℝ) * (1 - 1 / L) ^ (i + 1) := by ring

/-- **The process terminates.** After `⌈L log (r + 1)⌉ + 1` rounds the size bound is `0`. -/
theorem iterate_nextk_eq_zero {L : ℕ} (hL : 1 ≤ L) (r : ℕ) :
    (nextk L)^[⌈(L : ℝ) * Real.log (r + 1)⌉₊ + 1] r = 0 := by
  set s := ⌈(L : ℝ) * Real.log (r + 1)⌉₊ with hs
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hbase : (0 : ℝ) ≤ 1 - 1 / L := by
    have : (1 : ℝ) / L ≤ 1 := by rw [div_le_one hLR]; exact hL1
    linarith
  -- the geometric factor is at most `1 / (r + 1)`
  have hgeo : (1 - 1 / (L : ℝ)) ^ s ≤ 1 / ((r : ℝ) + 1) := by
    have hstep : (1 : ℝ) - 1 / L ≤ Real.exp (-(1 / L)) := by
      have := Real.add_one_le_exp (-(1 / (L : ℝ)))
      linarith
    have hpow : (1 - 1 / (L : ℝ)) ^ s ≤ Real.exp (-(1 / L)) ^ s :=
      pow_le_pow_left₀ hbase hstep s
    have hexpr : Real.exp (-(1 / (L : ℝ))) ^ s = Real.exp (-((s : ℝ) / L)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have hs' : (L : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) := by
      rw [hs]
      exact_mod_cast Nat.le_ceil _
    have hlog : Real.log ((r : ℝ) + 1) ≤ (s : ℝ) / L := by
      rw [le_div_iff₀ hLR]
      linarith
    have hone : (1 : ℝ) / ((r : ℝ) + 1) = Real.exp (-Real.log ((r : ℝ) + 1)) := by
      rw [Real.exp_neg, Real.exp_log hr1, one_div]
    rw [hone]
    refine hpow.trans ?_
    rw [hexpr]
    exact Real.exp_le_exp.2 (by linarith)
  -- hence the size bound has dropped to at most one
  have hJ := iterate_nextk_sub_one_le hL r s
  have hrcast : (((r - 1 : ℕ)) : ℝ) ≤ (r : ℝ) := by
    have : (r - 1 : ℕ) ≤ r := Nat.sub_le _ _
    exact_mod_cast this
  have hlt : ((((nextk L)^[s] r - 1 : ℕ)) : ℝ) < 1 := by
    have h1 : ((r - 1 : ℕ) : ℝ) * (1 - 1 / L) ^ s ≤ (r : ℝ) * (1 / ((r : ℝ) + 1)) := by
      refine mul_le_mul hrcast hgeo (by positivity) (Nat.cast_nonneg _)
    have h2 : (r : ℝ) * (1 / ((r : ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one hr1]
      linarith
    linarith
  have hle1 : (nextk L)^[s] r ≤ 1 := by
    have : (nextk L)^[s] r - 1 = 0 := by
      by_contra hne
      have h1 : 1 ≤ (nextk L)^[s] r - 1 := by omega
      have : (1 : ℝ) ≤ (((nextk L)^[s] r - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    omega
  rw [Function.iterate_succ_apply']
  rcases Nat.lt_or_ge ((nextk L)^[s] r) 1 with h | h
  · have hz : (nextk L)^[s] r = 0 := by omega
    rw [hz]
    simp [nextk]
  · have hz : (nextk L)^[s] r = 1 := by omega
    rw [hz]
    simp [nextk]

end HypergraphContainers.Sprinkle
