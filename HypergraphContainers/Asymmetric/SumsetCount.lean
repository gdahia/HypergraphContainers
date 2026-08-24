/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.SumsetTree
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting the containers for sets with small product set

This file turns the bound `M ^ u` of `AsymmetricContainers.tree_bound` into the explicit bound
`exp (O (ε⁻² √m (log n)^{3/2}))` of the product-set container family.
-/

open Finset
open scoped Pointwise

namespace AsymmetricContainers

section Estimates

variable {δ : ℝ}

lemma delta_le_neg_log (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) : δ ≤ -Real.log (1 - δ) := by
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  have h2 : (1 : ℝ) - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    linarith
  have h3 : Real.log (1 - δ) ≤ -δ := by
    have := Real.log_le_log h1 h2
    rwa [Real.log_exp] at this
  linarith

lemma wshrink_le (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (x : ℕ) :
    (wshrink δ x : ℝ) ≤ Real.log x / δ + 2 := by
  have hL := log_one_sub_pos hδ0 hδ1
  unfold wshrink
  split_ifs with hx
  · rw [hx]
    norm_num
  · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hx
    have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
    have hdiv : (0 : ℝ) ≤ Real.log x / (-Real.log (1 - δ)) := by positivity
    have h1 : ((⌈Real.log x / (-Real.log (1 - δ))⌉₊ : ℕ) : ℝ)
        ≤ Real.log x / (-Real.log (1 - δ)) + 1 := le_of_lt (Nat.ceil_lt_add_one hdiv)
    have h2 : Real.log x / (-Real.log (1 - δ)) ≤ Real.log x / δ :=
      div_le_div_of_nonneg_left hlog hδ0 (delta_le_neg_log hδ0 hδ1)
    push_cast
    linarith

lemma w3_zero_le {q m : ℕ} (hδ0 : 0 < δ) (hq : 0 < q) :
    (w3 δ q m 0 : ℝ) ≤ ((m : ℝ) + 1) / (δ * q) + 1 := by
  have hqpos : (0 : ℝ) < δ * q := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hw : w3 δ q m 0 = ⌈((m : ℝ) + 1) / (δ * q)⌉₊ := by
    unfold w3
    norm_num
  rw [hw]
  have hnn : (0 : ℝ) ≤ ((m : ℝ) + 1) / (δ * q) := by positivity
  exact le_of_lt (Nat.ceil_lt_add_one hnn)

end Estimates

/-! ### The product-set container family -/

lemma one_lt_log_three : 1 < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at this


/-- The potential of the root of the container tree. -/
lemma pot_le {G : Type*} [DecidableEq G] [Group G] {F₁ F₂ : Finset G} {δ Λ : ℝ} {q m n : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hΛ1 : 1 < Λ) (hq1 : 1 ≤ q) (hq1' : (1 : ℝ) ≤ q)
    (hmq : (m : ℝ) ≤ 2 * q * Λ) (hF1 : F₁.card = n) (hF2 : F₂.card = n)
    (hΛdef : Real.log n = Λ) :
    ((pot δ q m (F₁ * F₂) F₁ F₂ (F₁ * F₂) : ℕ) : ℝ) ≤ 10 * Λ / δ := by
  have hqpos : (0 : ℝ) < q := by linarith
  have hw1 : (wshrink δ F₁.card : ℝ) ≤ Λ / δ + 2 := by
    rw [hF1, ← hΛdef]
    exact wshrink_le hδ0 hδ1 n
  have hw2 : (wshrink δ F₂.card : ℝ) ≤ Λ / δ + 2 := by
    rw [hF2, ← hΛdef]
    exact wshrink_le hδ0 hδ1 n
  have hzero : ((F₁ * F₂) \ (F₁ * F₂)).card = 0 := by simp
  have hw3 : (w3 δ q m ((F₁ * F₂) \ (F₁ * F₂)).card : ℝ) ≤ (2 * Λ + 1) / δ + 1 := by
    rw [hzero]
    refine le_trans (w3_zero_le hδ0 hq1) ?_
    have h1 : ((m : ℝ) + 1) / q ≤ 2 * Λ + 1 := by
      rw [div_le_iff₀ hqpos]
      nlinarith [hmq, hq1']
    have h2 : ((m : ℝ) + 1) / (δ * q) = (((m : ℝ) + 1) / q) / δ := by
      rw [div_div, mul_comm]
    rw [h2]
    have h3 := div_le_div_of_nonneg_right h1 hδ0.le
    linarith
  have hsum : ((pot δ q m (F₁ * F₂) F₁ F₂ (F₁ * F₂) : ℕ) : ℝ)
      ≤ (Λ / δ + 2) + (Λ / δ + 2) + ((2 * Λ + 1) / δ + 1) := by
    rw [pot]
    push_cast
    linarith
  have hd1 : (1 : ℝ) ≤ Λ / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hd2 : (4 * Λ + 1) / δ ≤ 5 * (Λ / δ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hδ0.le
  have hd3 : (Λ / δ + 2) + (Λ / δ + 2) + ((2 * Λ + 1) / δ + 1) = (4 * Λ + 1) / δ + 5 := by
    field_simp
    ring
  have hd4 : 10 * Λ / δ = 10 * (Λ / δ) := by ring
  rw [hd3] at hsum
  rw [hd4]
  linarith

/-- The logarithm of the branching bound. -/
lemma logM_le {Λ : ℝ} {b n : ℕ} (hb1 : 1 ≤ b) (hn3 : 3 ≤ n) (hΛdef : Real.log n = Λ)
    (_hΛpos : 0 < Λ) :
    Real.log ((((b + 1) * (n ^ 2 + 1) ^ b) ^ 3 : ℕ) : ℝ) ≤ 12 * b * Λ := by
  have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hbn : ((b : ℝ) + 1) ≤ (n : ℝ) ^ b := by
    have h1 : (b : ℕ) + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
    have h2 : (2 : ℕ) ^ b ≤ n ^ b := Nat.pow_le_pow_left (by omega) b
    have h3 : ((b : ℕ) + 1 : ℕ) ≤ (n ^ b : ℕ) := le_trans h1 h2
    exact_mod_cast h3
  have hlogb : Real.log ((b : ℝ) + 1) ≤ (b : ℝ) * Λ := by
    refine le_trans (Real.log_le_log (by linarith) hbn) ?_
    rw [Real.log_pow, hΛdef]
  have hn2n : ((n : ℝ) ^ 2 + 1) ≤ (n : ℝ) ^ 3 := by nlinarith
  have hlogn2 : Real.log ((n : ℝ) ^ 2 + 1) ≤ 3 * Λ := by
    refine le_trans (Real.log_le_log (by positivity) hn2n) ?_
    rw [Real.log_pow, hΛdef]
    push_cast
    linarith
  have hcast : (((((b + 1) * (n ^ 2 + 1) ^ b) ^ 3 : ℕ)) : ℝ)
      = (((b : ℝ) + 1) * ((n : ℝ) ^ 2 + 1) ^ b) ^ 3 := by
    push_cast
    ring
  have hprod : (b : ℝ) * Real.log ((n : ℝ) ^ 2 + 1) ≤ (b : ℝ) * (3 * Λ) :=
    mul_le_mul_of_nonneg_left hlogn2 (by positivity)
  rw [hcast, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  linarith

/-- The final arithmetic estimate combining the depth and the branching bounds. -/
lemma key_le {Λ δ R U L S : ℝ} {b : ℕ}
    (hU : U ≤ 10 * Λ / δ) (_hUnn : 0 ≤ U) (hL : L ≤ 12 * b * Λ) (hLnn : 0 ≤ L)
    (hδ0 : 0 < δ) (hΛpos : 0 < Λ) (hinvδ : 1 / δ ≤ 2 ^ 108 * R) (hR0 : 0 ≤ R)
    (hSnn : 0 ≤ S) (hbΛ : (b : ℝ) * (Λ * Λ) ≤ 2 * (S * (Λ * Real.sqrt Λ))) :
    U * L ≤ 2 ^ 120 * R * S * (Λ * Real.sqrt Λ) := by
  have hsΛnn : (0 : ℝ) ≤ Real.sqrt Λ := Real.sqrt_nonneg _
  have hnnb : (0 : ℝ) ≤ (b : ℝ) * (Λ * Λ) := by positivity
  have hnnX : (0 : ℝ) ≤ R * (S * (Λ * Real.sqrt Λ)) := by positivity
  calc U * L ≤ (10 * Λ / δ) * (12 * b * Λ) := by
        refine mul_le_mul hU hL hLnn ?_
        positivity
    _ = 120 * (1 / δ) * ((b : ℝ) * (Λ * Λ)) := by
        rw [div_eq_mul_inv, one_div]
        ring
    _ ≤ 120 * (2 ^ 108 * R) * ((b : ℝ) * (Λ * Λ)) := by
        have h1 : (120 : ℝ) * (1 / δ) ≤ 120 * (2 ^ 108 * R) :=
          mul_le_mul_of_nonneg_left hinvδ (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 hnnb
    _ ≤ 120 * (2 ^ 108 * R) * (2 * (S * (Λ * Real.sqrt Λ))) :=
        mul_le_mul_of_nonneg_left hbΛ (by positivity)
    _ = (240 * 2 ^ 108) * (R * (S * (Λ * Real.sqrt Λ))) := by ring
    _ ≤ (2 ^ 120) * (R * (S * (Λ * Real.sqrt Λ))) := by
        refine mul_le_mul_of_nonneg_right ?_ hnnX
        have hp : (0 : ℝ) < 2 ^ 108 := by positivity
        have h240 : (240 : ℝ) ≤ 2 ^ 12 := by norm_num
        calc (240 : ℝ) * 2 ^ 108 ≤ 2 ^ 12 * 2 ^ 108 := by nlinarith
          _ = 2 ^ 120 := by rw [← pow_add]
    _ = 2 ^ 120 * R * S * (Λ * Real.sqrt Λ) := by ring

/-- **The product-set container family.**  If `log n ≤ s₂ ≤ m ≤ s₁² log n` and `s₁ ≤ s₂`, there
is a family of `exp (O (ε⁻² √m (log n)^{3/2}))` triples `(A₁, A₂, B)` such that every pair
`(X₁, X₂)` with `|Xᵢ| = sᵢ` and `|X₁X₂| ≤ m` is captured by one of them, and such that in every
member either both first classes are small or almost every product `a₁ a₂` lies in `B`. -/
theorem exists_productSet_containers (G : Type*) [DecidableEq G] [Group G] :
    ∃ K : ℝ, 0 < K ∧ ∀ (F₁ F₂ : Finset G) (n s₁ s₂ m : ℕ) (ε : ℝ),
      3 ≤ n → F₁.card = n → F₂.card = n → 0 < ε → ε < 1 →
      Real.log n ≤ s₂ → s₂ ≤ m → (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log n → s₁ ≤ s₂ →
      ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
        (𝒜.card : ℝ) ≤
          Real.exp (K * (ε ^ 2)⁻¹ * Real.sqrt m * Real.log n ^ (3 / 2 : ℝ)) ∧
        (∀ X₁ ⊆ F₁, ∀ X₂ ⊆ F₂, X₁.card = s₁ → X₂.card = s₂ → (X₁ * X₂).card ≤ m →
          ∃ A ∈ 𝒜, X₁ ⊆ A.1 ∧ X₂ ⊆ A.2.1 ∧ A.2.2 ⊆ X₁ * X₂) ∧
        (∀ A ∈ 𝒜, A.1 ⊆ F₁ ∧ A.2.1 ⊆ F₂ ∧ A.2.2 ⊆ F₁ * F₂ ∧
          ((max A.1.card A.2.1.card : ℝ) ≤ (m : ℝ) / Real.log n ∨
            ((((A.1 ×ˢ A.2.1).filter fun p => p.1 * p.2 ∉ A.2.2).card : ℝ)
              ≤ ε ^ 2 * A.1.card * A.2.1.card))) := by
  refine ⟨2 ^ 120, by positivity, ?_⟩
  intro F₁ F₂ n s₁ s₂ m ε hn3 hF1 hF2 hε0 hε1 hΛs2 hs2m hms1 hs12
  classical
  set Λ := Real.log n with hΛdef
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hΛ1 : 1 < Λ := lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hn3')
  have hΛpos : (0 : ℝ) < Λ := by linarith
  -- the parameters
  set R := (ε ^ 2)⁻¹ with hRdef
  have hεsq : (0 : ℝ) < ε ^ 2 := by positivity
  have hεsq1 : ε ^ 2 < 1 := by nlinarith
  have hR0 : 0 < R := by positivity
  have hRε : R * ε ^ 2 = 1 := inv_mul_cancel₀ (ne_of_gt hεsq)
  set δ := shrinkConst 2 1 R with hδdef
  have hδ0 : 0 < δ := shrinkConst_pos hR0
  have hδ1 : δ ≤ 1 / 2 := shrinkConst_le_half
  have hδlow : ε ^ 2 / 2 ^ 108 ≤ δ := by
    rw [hδdef, shrinkConst]
    refine le_min ?_ ?_
    · refine le_trans (div_le_div_of_nonneg_right hεsq1.le (by norm_num)) ?_
      norm_num
    · rw [hRdef, show (12 * (2 + 1) ^ 2 : ℕ) = 108 by norm_num]
      refine le_of_eq ?_
      rw [one_div, mul_inv, inv_inv]
      ring
  -- the numerical parameters
  set q := ⌊(m : ℝ) / Λ⌋₊ with hqdef
  set b := ⌈Real.sqrt q⌉₊ with hbdef
  have hs2m' : (s₂ : ℝ) ≤ m := by exact_mod_cast hs2m
  have hmΛ : Λ ≤ (m : ℝ) := le_trans hΛs2 hs2m'
  have hmq1 : (1 : ℝ) ≤ (m : ℝ) / Λ := (one_le_div hΛpos).2 hmΛ
  have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast hmq1)
  have hqle : (q : ℝ) ≤ (m : ℝ) / Λ := Nat.floor_le (by positivity)
  have hqm : q ≤ m := by
    have h1 : (m : ℝ) / Λ ≤ (m : ℝ) := by
      rw [div_le_iff₀ hΛpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    calc q ≤ ⌊(m : ℝ)⌋₊ := Nat.floor_le_floor h1
      _ = m := Nat.floor_natCast m
  have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := by linarith
  have hmq : (m : ℝ) ≤ 2 * q * Λ := by
    have h1 : (m : ℝ) / Λ < q + 1 := Nat.lt_floor_add_one _
    have h2 : (q : ℝ) + 1 ≤ 2 * q := by linarith
    have : (m : ℝ) / Λ ≤ 2 * q := by linarith
    rw [div_le_iff₀ hΛpos] at this
    linarith
  have hsq1 : (1 : ℝ) ≤ Real.sqrt q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq1)
  have hb1 : 1 ≤ b := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) := le_trans hsq1 (Nat.le_ceil _)
    exact_mod_cast h1
  have hsqb : Real.sqrt q ≤ (b : ℝ) := Nat.le_ceil _
  have hbq : q ≤ b * b := by
    have hs : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hqpos.le
    have h1 : (q : ℝ) ≤ (b : ℝ) * b := by nlinarith [Real.sqrt_nonneg ((q : ℝ))]
    exact_mod_cast h1
  have hs1sq : (q : ℝ) ≤ (s₁ : ℝ) ^ 2 := by
    have h1 : (m : ℝ) / Λ ≤ (s₁ : ℝ) ^ 2 := by
      rw [div_le_iff₀ hΛpos]
      linarith
    linarith [hqle]
  have hbs1 : b ≤ s₁ := by
    rw [hbdef, Nat.ceil_le]
    have h1 : Real.sqrt q ≤ Real.sqrt ((s₁ : ℝ) ^ 2) := Real.sqrt_le_sqrt hs1sq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hbm : b ≤ m := le_trans hbs1 (le_trans hs12 hs2m)
  have hbub : (b : ℝ) ≤ Real.sqrt q + 1 := by
    rw [hbdef]
    exact le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
  have hn1 : 1 ≤ n := by omega
  have hN1 : F₁.card ≤ n ^ 2 := by
    rw [hF1, sq]
    exact Nat.le_mul_of_pos_left _ hn1
  have hN2 : F₂.card ≤ n ^ 2 := by
    rw [hF2, sq]
    exact Nat.le_mul_of_pos_left _ hn1
  have hN3 : (F₁ * F₂).card ≤ n ^ 2 := by
    refine le_trans Finset.card_mul_le ?_
    rw [hF1, hF2, sq]
  -- run the tree
  set u := pot δ q m (F₁ * F₂) F₁ F₂ (F₁ * F₂) with hudef
  set M := ((b + 1) * (n ^ 2 + 1) ^ b) ^ 3 with hMdef
  obtain ⟨𝒜, hcard, hprop, hcover⟩ :=
    tree_bound (F₁ := F₁) (F₂ := F₂) (R := R) (ε := ε) (b := b) (q := q) (m := m)
      (s₁ := s₁) (s₂ := s₂) (N := n ^ 2) hR0 hRε hq1 hqm hb1 hbq hbm hbs1 hs12 hN1 hN2 hN3
      u F₁ F₂ (F₁ * F₂) subset_rfl subset_rfl subset_rfl (le_refl _)
  rw [← hMdef] at hcard
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by positivity)
  have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hupot : (u : ℝ) ≤ 10 * Λ / δ := by
    rw [hudef]
    exact pot_le hδ0 hδ1 hΛ1 hq1 hq1' hmq hF1 hF2 hΛdef.symm
  have hlogM : Real.log M ≤ 12 * b * Λ := by
    rw [hMdef]
    exact logM_le hb1 hn3 hΛdef.symm hΛpos
  clear_value M u b q δ R Λ
  refine ⟨𝒜, ?_, ?_, ?_⟩
  · -- the analytic estimate
    have hsΛ : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛpos.le
    have hsΛpos : (0 : ℝ) < Real.sqrt Λ := Real.sqrt_pos.2 hΛpos
    have hsmnn : (0 : ℝ) ≤ Real.sqrt m := Real.sqrt_nonneg _
    have hsΛsm : Real.sqrt Λ ≤ Real.sqrt m := Real.sqrt_le_sqrt hmΛ
    have hsqm : Real.sqrt q * Real.sqrt Λ ≤ Real.sqrt m := by
      rw [← Real.sqrt_mul hqpos.le]
      refine Real.sqrt_le_sqrt ?_
      have := hqle
      rw [le_div_iff₀ hΛpos] at this
      linarith
    have hbΛ : (b : ℝ) * (Λ * Λ) ≤ 2 * (Real.sqrt m * (Λ * Real.sqrt Λ)) := by
      have e1 : (Real.sqrt q * Real.sqrt Λ) * (Λ * Real.sqrt Λ)
          ≤ Real.sqrt m * (Λ * Real.sqrt Λ) :=
        mul_le_mul_of_nonneg_right hsqm (by positivity)
      have e2 : Real.sqrt Λ * (Λ * Real.sqrt Λ) ≤ Real.sqrt m * (Λ * Real.sqrt Λ) :=
        mul_le_mul_of_nonneg_right hsΛsm (by positivity)
      have e3 : (Real.sqrt q * Real.sqrt Λ) * (Λ * Real.sqrt Λ)
          = Real.sqrt q * (Λ * Λ) := by
        linear_combination (Real.sqrt q * Λ) * hsΛ
      have e4 : Real.sqrt Λ * (Λ * Real.sqrt Λ) = Λ * Λ := by
        linear_combination Λ * hsΛ
      have e5 : (b : ℝ) * (Λ * Λ) ≤ (Real.sqrt q + 1) * (Λ * Λ) :=
        mul_le_mul_of_nonneg_right hbub (by positivity)
      rw [e3] at e1
      rw [e4] at e2
      have e6 : (Real.sqrt q + 1) * (Λ * Λ) = Real.sqrt q * (Λ * Λ) + Λ * Λ := by ring
      linarith [e1, e2, e5, e6]
    have hinvδ : 1 / δ ≤ 2 ^ 108 * R := by
      have h1 : (0 : ℝ) < ε ^ 2 / 2 ^ 108 := by positivity
      have h2 := one_div_le_one_div_of_le h1 hδlow
      refine le_trans h2 (le_of_eq ?_)
      rw [one_div_div, div_eq_mul_inv, hRdef]
    have hlogMnn : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM1'
    have hkey : (u : ℝ) * Real.log M
        ≤ 2 ^ 120 * R * Real.sqrt m * (Λ * Real.sqrt Λ) := by
      have hnnb : (0 : ℝ) ≤ (b : ℝ) * (Λ * Λ) := by positivity
      have hnnX : (0 : ℝ) ≤ R * (Real.sqrt m * (Λ * Real.sqrt Λ)) := by positivity
      calc (u : ℝ) * Real.log M ≤ (10 * Λ / δ) * (12 * b * Λ) := by
            refine mul_le_mul hupot hlogM hlogMnn ?_
            positivity
        _ = 120 * (1 / δ) * ((b : ℝ) * (Λ * Λ)) := by
            rw [div_eq_mul_inv, one_div]
            ring
        _ ≤ 120 * (2 ^ 108 * R) * ((b : ℝ) * (Λ * Λ)) := by
            have h1 : (120 : ℝ) * (1 / δ) ≤ 120 * (2 ^ 108 * R) :=
              mul_le_mul_of_nonneg_left hinvδ (by norm_num)
            exact mul_le_mul_of_nonneg_right h1 hnnb
        _ ≤ 120 * (2 ^ 108 * R) * (2 * (Real.sqrt m * (Λ * Real.sqrt Λ))) :=
            mul_le_mul_of_nonneg_left hbΛ (by positivity)
        _ = (240 * 2 ^ 108) * (R * (Real.sqrt m * (Λ * Real.sqrt Λ))) := by ring
        _ ≤ (2 ^ 120) * (R * (Real.sqrt m * (Λ * Real.sqrt Λ))) := by
            refine mul_le_mul_of_nonneg_right ?_ hnnX
            have hp : (0 : ℝ) < 2 ^ 108 := by positivity
            have h240 : (240 : ℝ) ≤ 2 ^ 12 := by norm_num
            calc (240 : ℝ) * 2 ^ 108 ≤ 2 ^ 12 * 2 ^ 108 := by nlinarith
              _ = 2 ^ 120 := by rw [← pow_add]
        _ = 2 ^ 120 * R * Real.sqrt m * (Λ * Real.sqrt Λ) := by ring
    have hrpow : Λ ^ (3 / 2 : ℝ) = Λ * Real.sqrt Λ := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hΛpos, Real.rpow_one]
    rw [hrpow]
    refine le_trans ?_ (Real.exp_le_exp.2 hkey)
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    have hMu : ((M : ℝ)) ^ u = Real.exp ((u : ℝ) * Real.log M) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hMpos u)]
    rw [← hMu]
    exact_mod_cast hcard
  · intro X₁ hX1 X₂ hX2 hc1 hc2 hmX
    exact hcover X₁ hX1 X₂ hX2 hc1 hc2 hmX (by simp)
  · intro A hA
    obtain ⟨h1, h2, _, h4, h5⟩ := hprop A hA
    refine ⟨h1, h2, h4, ?_⟩
    rcases h5 with h | h
    · refine Or.inl ?_
      have h6 : ((max A.1.card A.2.1.card : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast h
      rw [Nat.cast_max] at h6
      linarith [hqle]
    · exact Or.inr h

end AsymmetricContainers
