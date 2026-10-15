/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.InterpolatingAlgorithm
public import HypergraphContainers.Sprinkle.Rounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The cover container lemma with logarithmic dependence on the uniformity

This file derives, from the interpolating container lemma (Theorem E) of Campos and Samotij, a
cover container lemma whose fingerprints have `O(q (log n)(log r) |V| / δ)` elements and whose
covers have nonempty edges.

The construction sprinkles: Theorem E supplies a hypergraph `𝓖` on the container whose independent
sets are all reasonably likely to be sampled, and repeated conditioning on an independent sample
shrinks the edges of `𝓖` a fixed fraction at a time until nothing is left. What is discarded along
the way is the cover.

## Main results

* `HypergraphContainers.Sprinkle.exists_containers_cover_finset` : the container lemma for
  finite families of finite sets, with the number of rounds made explicit.
-/

@[expose] public section

open Finset

namespace HypergraphContainers.Sprinkle

open HypergraphContainers

variable {α : Type*} [DecidableEq α]

/-- The number of sprinkling rounds used for a ground set with `n` vertices and uniformity `r`. -/
noncomputable def roundCount (n r : ℕ) : ℕ :=
  ⌈((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) * Real.log (r + 1)⌉₊ + 1

lemma one_le_roundCount (n r : ℕ) : 1 ≤ roundCount n r := Nat.le_add_left _ _

/-! ### The round count is logarithmic -/

/-- `Real.log (n + 1) ≤ 1 + Real.log n`. -/
lemma log_succ_le (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ 1 + Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  linarith

/-- One plus a logarithm is at least one. -/
lemma one_le_one_add_log (n : ℕ) : (1 : ℝ) ≤ 1 + Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have := Real.log_nonneg this
  linarith

/-- **The round count is `O((log n)(log r))`.** -/
lemma roundCount_le (n r : ℕ) :
    (roundCount n r : ℝ) ≤ 7 * (1 + Real.log n) * (1 + Real.log r) := by
  set A := 1 + Real.log n with hA
  set B := 1 + Real.log r with hB
  have hA1 : (1 : ℝ) ≤ A := one_le_one_add_log n
  have hB1 : (1 : ℝ) ≤ B := one_le_one_add_log r
  have hlogn : Real.log ((n : ℝ) + 1) ≤ A := log_succ_le n
  have hlogr : Real.log ((r : ℝ) + 1) ≤ B := log_succ_le r
  have hlogr0 : 0 ≤ Real.log ((r : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _; linarith)
  -- the discrete logarithm is at most twice the real one
  have hnl : ((Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) := by
    have hpow : (2 : ℕ) ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ (Nat.log 2 (n + 1)) ≤ (n : ℝ) + 1 := by
      have : (((2 : ℕ) ^ Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hpow
      push_cast at this
      exact this
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have h2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      norm_num at this ⊢
      linarith
    have hcast : (0 : ℝ) ≤ ((Nat.log 2 (n + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hlog, h2, hcast]
  -- assemble
  have hL₀ : (((Nat.log 2 (n + 1) + 3 : ℕ)) : ℝ) ≤ 5 * A := by
    push_cast
    nlinarith [hnl, hlogn, hA1]
  have hceil : (⌈((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) * Real.log ((r : ℝ) + 1)⌉₊ : ℝ)
      ≤ ((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) * Real.log ((r : ℝ) + 1) + 1 := by
    have := Nat.ceil_lt_add_one (a := ((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) * Real.log ((r : ℝ) + 1))
      (mul_nonneg (Nat.cast_nonneg _) hlogr0)
    linarith
  have hprod : ((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) * Real.log ((r : ℝ) + 1) ≤ 5 * A * B := by
    have h1 : (0 : ℝ) ≤ ((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hL₀, hlogr, hlogr0, hA1]
  have hAB : (1 : ℝ) ≤ A * B := by nlinarith
  have hcast : ((roundCount n r : ℕ) : ℝ)
      = (⌈((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) * Real.log ((r : ℝ) + 1)⌉₊ : ℝ) + 1 := by
    rw [roundCount]
    push_cast
    ring
  rw [hcast]
  linarith [hceil, hprod, hAB]

/-! ### The cover for a single container -/

/-- **The cover produced by the whole process.** Applied to the hypergraph supplied by Theorem E,
the sprinkling produces a family of nonempty edges of `C` covering all edges of `𝓖` with at most
`r` vertices, of `q`-weight at most `20 m q δ |C|`. -/
theorem exists_cover_core {C : Finset α} {𝓖 : Finset (Finset α)} {p q δ : ℝ} {r : ℕ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hpq : p = 32 * q)
    (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) {L₀ : ℕ} (hL₀ : 3 ≤ L₀) (hL₀C : C.card + 1 ≤ 2 ^ L₀)
    {m : ℕ} (hm : (nextk L₀)^[m] r = 0)
    (h𝓖C : ∀ E ∈ 𝓖, E ⊆ C) (h𝓖2 : ∀ E ∈ 𝓖, 2 ≤ E.card)
    (hhc : ∀ L ∈ indep C 𝓖, (1 - δ) ^ L.card * p ^ L.card * prob p C (indep C 𝓖)
            ≤ prob p C {J ∈ indep C 𝓖 | L ⊆ J}) :
    ∃ 𝓕 : Finset (Finset α), (∀ E ∈ 𝓕, E ⊆ C ∧ E.Nonempty) ∧
      (∀ E ∈ 𝓖, E.card ≤ r → ∃ F ∈ 𝓕, F ⊆ E) ∧
      wt q 𝓕 ≤ 20 * m * (q * δ * C.card) := by
  classical
  have hempty : (∅ : Finset α) ∉ 𝓖 := fun h ↦ by simpa using h𝓖2 ∅ h
  have hU : (∅ : Finset α) ∈ indep C 𝓖 := empty_mem_indep hempty
  obtain ⟨𝓕, h1, h2, h3⟩ := exists_cover_of_iterate hp₀ hp₁ hq₀ hpq hδ₀ hδ hL₀ hL₀C h𝓖C h𝓖2 hhc
    m r hm ∅ 0 hU (by simp) le_rfl {E ∈ 𝓖 | E.card ≤ r}
    (by rw [sdiffEdges_empty]; exact Finset.filter_subset ..)
    (fun E hE ↦ (Finset.mem_filter.1 hE).2)
  refine ⟨𝓕, h1, fun E hE hEr ↦ h2 E (Finset.mem_filter.2 ⟨hE, hEr⟩), ?_⟩
  simpa using h3

/-! ### The container lemma -/

omit [DecidableEq α] in
/-- **The cover container lemma with logarithmic dependence** (finite form).

For `0 < q < δ < 1/2` the independent sets of a family `𝓗₀` of rank at most `r` on a finite set
`V` admit fingerprints with at most `640 m q |V| / δ` elements, where `m = roundCount |V| r` is
`O((log |V|)(log r))`, whose containers carry a family of nonempty sets of `q`-weight at most
`δ q |C|` covering the edges inside the container. -/
theorem exists_containers_cover_finset {V : Finset α} {𝓗₀ : Finset (Finset α)} {r : ℕ}
    {q δ : ℝ} (hsub : ∀ E ∈ 𝓗₀, E ⊆ V) (hrank : ∀ E ∈ 𝓗₀, E.card ≤ r)
    (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Finset (Finset α)) (g f : Finset α → Finset α),
      (∀ I ⊆ V, (∀ E ∈ 𝓗₀, ¬ E ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V ∧ f S ⊆ V ∧
        (S.card : ℝ) ≤ 640 * (roundCount V.card r) * q * V.card / δ ∧
        ∃ 𝓕 : Finset (Finset α), (∀ E ∈ 𝓕, E ⊆ f S ∧ E.Nonempty) ∧
          (∀ F ∈ 𝓗₀, F ⊆ f S → ∃ E ∈ 𝓕, E ⊆ F) ∧
          wt q 𝓕 ≤ δ * q * (f S).card := by
  classical
  set m := roundCount V.card r with hmdef
  have hm1 : 1 ≤ m := one_le_roundCount _ _
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hδ₀ : 0 < δ := hq₀.trans hqδ
  set p : ℝ := 32 * q with hpdef
  set δE : ℝ := δ / (20 * m) with hδEdef
  have hδE₀ : 0 < δE := by rw [hδEdef]; positivity
  have hδEδ : δE ≤ δ / 20 := by
    rw [hδEdef, div_le_div_iff_of_pos_left hδ₀ (by positivity) (by norm_num)]
    linarith
  have hδEhalf : δE ≤ 1 / 2 := by linarith [hδEδ, hδ]
  have hδE1 : δE < 1 := by linarith
  by_cases hcase : p ≤ δE
  · -- the substantial case
    have hp₀ : 0 < p := by rw [hpdef]; positivity
    have hp₁ : p < 1 := by linarith [hcase, hδEhalf]
    obtain ⟨𝒮, g, f, hmain, hrest⟩ :=
      exists_containers_interpolating_finset (V := V) (𝓗₀ := 𝓗₀) (p := p) (δ := δE)
        hsub hp₀ hcase hδE1
    refine ⟨𝒮, g, f, hmain, fun S hS ↦ ?_⟩
    obtain ⟨hSV, hfSV, hcard, 𝓖, h𝓖sub, h𝓖2, h𝓖cov, h𝓖hc⟩ := hrest S hS
    refine ⟨hSV, hfSV, ?_, ?_⟩
    · -- the fingerprint bound
      rw [le_div_iff₀ hδ₀]
      have h1 : δE * S.card ≤ p * V.card := hcard
      have h2 : (S.card : ℝ) * δ = 20 * m * (δE * S.card) := by
        rw [hδEdef]; field_simp
      rw [h2]
      calc 20 * (m : ℝ) * (δE * S.card) ≤ 20 * m * (p * V.card) := by
            have : (0 : ℝ) ≤ 20 * (m : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left h1 this
        _ = 640 * m * q * V.card := by rw [hpdef]; ring
    · -- the cover
      set C := f S \ S with hCdef
      have hCV : C ⊆ V := Finset.sdiff_subset.trans hfSV
      have hCfS : C ⊆ f S := Finset.sdiff_subset
      set L₀ := Nat.log 2 (V.card + 1) + 3 with hL₀def
      have hL₀3 : 3 ≤ L₀ := Nat.le_add_left _ _
      have hL₀C : C.card + 1 ≤ 2 ^ L₀ := by
        have h1 : C.card ≤ V.card := Finset.card_le_card hCV
        have h2 : V.card + 1 < 2 ^ (Nat.log 2 (V.card + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) _
        have h3 : (2 : ℕ) ^ (Nat.log 2 (V.card + 1) + 1) ≤ 2 ^ L₀ :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hiter : (nextk L₀)^[m] r = 0 := by
        rw [hmdef, roundCount, hL₀def]
        exact iterate_nextk_eq_zero (by omega) r
      obtain ⟨𝓕, h1, h2, h3⟩ := exists_cover_core hp₀ hp₁ hq₀ rfl hδE₀ hδEhalf hL₀3 hL₀C hiter
        h𝓖sub h𝓖2 h𝓖hc
      refine ⟨𝓕, fun E hE ↦ ⟨(h1 E hE).1.trans hCfS, (h1 E hE).2⟩, ?_, ?_⟩
      · intro F hF hFsub
        obtain ⟨E, hE, hEF⟩ := h𝓖cov F hF hFsub
        have hEr : E.card ≤ r := by
          exact (Finset.card_le_card hEF).trans (hrank F hF)
        obtain ⟨G, hG, hGE⟩ := h2 E hE hEr
        exact ⟨G, hG, hGE.trans hEF⟩
      · refine h3.trans ?_
        have hstep : 20 * (m : ℝ) * (q * δE * C.card) = δ * q * C.card := by
          rw [hδEdef]; field_simp
        rw [hstep]
        have hcards : ((C.card : ℝ)) ≤ ((f S).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hCfS
        have : (0 : ℝ) ≤ δ * q := by positivity
        exact mul_le_mul_of_nonneg_left hcards this
  · -- the fingerprint bound is vacuous: take the independent sets themselves
    push Not at hcase
    have hbig : (V.card : ℝ) ≤ 640 * (m : ℝ) * q * V.card / δ := by
      rw [le_div_iff₀ hδ₀]
      have h1 : δ < 640 * (m : ℝ) * q := by
        have : δ / (20 * m) < 32 * q := by rw [← hδEdef, ← hpdef]; exact hcase
        rw [div_lt_iff₀ (by positivity)] at this
        nlinarith [this]
      have h2 : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine ⟨indep V 𝓗₀, id, id, ?_, ?_⟩
    · intro I hIV hIind
      exact ⟨mem_indep.2 ⟨hIV, hIind⟩, Finset.Subset.refl I, Finset.Subset.refl I⟩
    · intro S hS
      obtain ⟨hSV, hSind⟩ := mem_indep.1 hS
      refine ⟨hSV, hSV, ?_, ∅, by simp, ?_, ?_⟩
      · calc (S.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_le_card hSV
          _ ≤ _ := hbig
      · intro F hF hFsub
        exact absurd hFsub (hSind F hF)
      · simp only [wt_empty]
        positivity

end HypergraphContainers.Sprinkle
