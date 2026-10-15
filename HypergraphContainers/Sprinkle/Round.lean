/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Sprinkle.Entropy
public import HypergraphContainers.Sprinkle.Switch
public import HypergraphContainers.Weight

/-!
# One round of sprinkling

This file assembles the estimates of `HypergraphContainers.Sprinkle.Switch` and
`HypergraphContainers.Sprinkle.Entropy` into a single statement: given a hypergraph `𝓖` on a
finite set `C` satisfying the hardcore condition of Theorem E and a subfamily `𝓖'` of the surviving
edges with at most `k` vertices each, one can choose a further sample `X` such that the edges of
`𝓖'` that are *not* reduced below `k'` vertices have small `q`-weight.

## Main results

* `card_sing_le` : the number of singleton edges created by a sample `U` is at most
  `δ|C| + (2δ/p)|U|`. This is where the hardcore condition and Proposition 2.2 are used.
* `exists_round` : the choice of `X`, by averaging.
-/

@[expose] public section

open Finset

namespace HypergraphContainers.Sprinkle

open HypergraphContainers

variable {α : Type*} [DecidableEq α] {p q δ : ℝ} {C U X : Finset α} {𝓖 𝓖' : Finset (Finset α)}

/-! ### Counting small sets -/

omit [DecidableEq α] in
/-- There are at most `(n + 1) ^ j` subsets of an `n`-element set with at most `j` elements. -/
lemma card_filter_card_le (C : Finset α) (j : ℕ) :
    ({T ∈ C.powerset | T.card ≤ j}).card ≤ (C.card + 1) ^ j := by
  classical
  have hsub : {T ∈ C.powerset | T.card ≤ j} ⊆ (Finset.range (j + 1)).biUnion
      (fun l ↦ C.powersetCard l) := by
    intro T hT
    obtain ⟨hTC, hTj⟩ := Finset.mem_filter.1 hT
    exact Finset.mem_biUnion.2 ⟨T.card, Finset.mem_range.2 (by omega),
      Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 hTC, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  simp only [Finset.card_powersetCard]
  clear hsub
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h1 : C.card.choose (j + 1) ≤ C.card * (C.card + 1) ^ j :=
      (Nat.choose_le_pow _ _).trans (by
        rcases Nat.eq_zero_or_pos C.card with h | h
        · simp [h]
        · calc C.card ^ (j + 1) = C.card * C.card ^ j := by ring
            _ ≤ C.card * (C.card + 1) ^ j :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) j))
    calc ∑ l ∈ Finset.range (j + 1), C.card.choose l + C.card.choose (j + 1)
        ≤ (C.card + 1) ^ j + C.card * (C.card + 1) ^ j := Nat.add_le_add ih h1
      _ = (C.card + 1) ^ (j + 1) := by ring

/-! ### Two logarithm estimates -/

lemma neg_log_one_sub_le (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) : -Real.log (1 - δ) ≤ 2 * δ := by
  rcases eq_or_lt_of_le hδ₀ with h | hδpos
  · simp [← h]
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  have hexp : Real.exp (-(2 * δ)) ≤ 1 - δ := by
    have h2 : (0 : ℝ) < 1 + 2 * δ := by linarith
    have h3 : Real.exp (-(2 * δ)) ≤ (1 + 2 * δ)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) h2]
      linarith [Real.add_one_le_exp (2 * δ)]
    refine h3.trans ?_
    rw [inv_le_iff_one_le_mul₀ h2]
    nlinarith
  have := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at this
  linarith

lemma le_neg_log_one_sub (hp₁ : p < 1) : p ≤ -Real.log (1 - p) := by
  have h1 : (0 : ℝ) < 1 - p := by linarith
  have hexp : (1 : ℝ) - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have := Real.log_le_log h1 hexp
  rw [Real.log_exp] at this
  linarith

/-! ### The number of singleton edges created by a sample -/

/-- **The hardcore condition controls the singleton edges.** Let `𝓖` be a hypergraph on `C` all of
whose edges have at least two vertices, satisfying the hardcore condition of Theorem E with
parameter `δ`. For every independent set `U`, the reduced family `∂*_U 𝓖` has at most
`δ|C| + (2δ/p)|U|` singleton edges.

The hardcore condition applied to singletons says that `C_p` is dense conditioned on being
independent, so Proposition 2.2 makes `ℙ(C_p ∈ ℐ(𝓖))` at least `(1 - p) ^ (δ|C|)`; applied to `U`
it says that `ℙ(C_p ∈ ℐ(∂*_U 𝓖))` is at least `(1 - δ) ^ |U|` times that, while a family with `σ`
singleton edges has independence probability at most `(1 - p) ^ σ`. -/
lemma card_sing_le (hp₀ : 0 < p) (hp₁ : p < 1) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2)
    (h𝓖2 : ∀ E ∈ 𝓖, 2 ≤ E.card)
    (hhc : ∀ L ∈ indep C 𝓖, (1 - δ) ^ L.card * p ^ L.card * prob p C (indep C 𝓖)
            ≤ prob p C {J ∈ indep C 𝓖 | L ⊆ J})
    (hU : U ∈ indep C 𝓖) :
    ((sing C (sdiffEdges U 𝓖)).card : ℝ) ≤ δ * C.card + 2 * δ / p * U.card := by
  classical
  have hδ1 : δ < 1 := by linarith
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hempty : (∅ : Finset α) ∉ 𝓖 := fun h ↦ by simpa using h𝓖2 ∅ h
  set Z := prob p C (indep C 𝓖) with hZdef
  have hZpos : 0 < Z := prob_pos hp₀ hp₁ (indep_nonempty hempty)
  have hℓ : Real.log (1 - p) < 0 := Real.log_neg h1p (by linarith)
  -- the hardcore condition at singletons makes the conditioned sample dense
  have hdens : (1 - δ) * p * C.card * Z ≤ ∑ J ∈ indep C 𝓖, wgt p C J * J.card := by
    rw [sum_card_wgt_eq]
    have hsingle : ∀ v ∈ C, ({v} : Finset α) ∈ indep C 𝓖 := by
      intro v hv
      refine mem_indep.2 ⟨Finset.singleton_subset_iff.2 hv, fun E hE hEv ↦ ?_⟩
      have h1 := h𝓖2 E hE
      have h2 := Finset.card_le_card hEv
      rw [Finset.card_singleton] at h2
      omega
    have hterm : ∀ v ∈ C, (1 - δ) * p * Z ≤ ∑ J ∈ {J ∈ indep C 𝓖 | v ∈ J}, wgt p C J := by
      intro v hv
      have hv' := hhc {v} (hsingle v hv)
      rw [Finset.card_singleton, pow_one, pow_one] at hv'
      have hfil : {J ∈ indep C 𝓖 | ({v} : Finset α) ⊆ J} = {J ∈ indep C 𝓖 | v ∈ J} :=
        Finset.filter_congr fun J _ ↦ by simp
      rwa [hfil, prob_eq_sum_wgt] at hv'
    calc (1 - δ) * p * C.card * Z = ∑ _v ∈ C, (1 - δ) * p * Z := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  -- Proposition 2.2 turns density into a lower bound on the probability
  have hprop := log_mul_prob_ge hp₀ hp₁ C (indep C 𝓖) (fun J hJ ↦ (mem_indep.1 hJ).1)
    (fun J hJ _ _ ↦ indep_mono_subset hJ (Finset.erase_subset _ _)) (empty_mem_indep hempty)
  have hpz : 0 < p * Z := mul_pos hp₀ hZpos
  have hlogZ : δ * C.card * Real.log (1 - p) ≤ Real.log Z := by
    have h1 : (C.card : ℝ) * (p * Z) - (∑ J ∈ indep C 𝓖, wgt p C J * J.card)
        ≤ δ * (p * Z) * C.card := by nlinarith [hdens]
    have h2 := mul_le_mul_of_nonpos_right h1 hℓ.le
    have h3 : (p * Z) * (δ * (C.card : ℝ) * Real.log (1 - p)) ≤ (p * Z) * Real.log Z := by
      calc (p * Z) * (δ * (C.card : ℝ) * Real.log (1 - p))
          = δ * (p * Z) * (C.card : ℝ) * Real.log (1 - p) := by ring
        _ ≤ ((C.card : ℝ) * (p * Z) - (∑ J ∈ indep C 𝓖, wgt p C J * J.card))
              * Real.log (1 - p) := h2
        _ ≤ (p * Z) * Real.log Z := hprop
    exact le_of_mul_le_mul_left h3 hpz
  -- the hardcore condition at `U` compares the two probabilities
  have hUC : U ⊆ C := (mem_indep.1 hU).1
  have hUhc := hhc U hU
  rw [prob_indep_sdiffEdges hUC p 𝓖] at hUhc
  have hkey : (1 - δ) ^ U.card * Z ≤ prob p C (indep C (sdiffEdges U 𝓖)) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hp₀ U.card)
    calc p ^ U.card * ((1 - δ) ^ U.card * Z)
        = (1 - δ) ^ U.card * p ^ U.card * Z := by ring
      _ ≤ _ := hUhc
  have hkey2 : (1 - δ) ^ U.card * Z ≤ (1 - p) ^ (sing C (sdiffEdges U 𝓖)).card :=
    hkey.trans (prob_indep_le_pow hp₀.le hp₁.le _ _)
  set σ := (sing C (sdiffEdges U 𝓖)).card with hσ
  have hlog := Real.log_le_log (by positivity) hkey2
  rw [Real.log_mul (by positivity) hZpos.ne', Real.log_pow, Real.log_pow] at hlog
  -- put the two estimates together
  have hm : -Real.log (1 - δ) ≤ 2 * δ := neg_log_one_sub_le hδ₀.le hδ
  have hpl : p ≤ -Real.log (1 - p) := le_neg_log_one_sub hp₁
  have hchain : ((σ : ℝ) - δ * C.card) * (-Real.log (1 - p)) ≤ (U.card : ℝ) * (2 * δ) := by
    have h1 : ((σ : ℝ) - δ * C.card) * (-Real.log (1 - p))
        ≤ (U.card : ℝ) * (-Real.log (1 - δ)) := by nlinarith [hlog, hlogZ]
    have h2 : (U.card : ℝ) * (-Real.log (1 - δ)) ≤ (U.card : ℝ) * (2 * δ) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    linarith
  have hfinal : ((σ : ℝ) - δ * C.card) * p ≤ 2 * δ * U.card := by
    rcases le_or_gt ((σ : ℝ) - δ * C.card) 0 with h | h
    · have : ((σ : ℝ) - δ * C.card) * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hp₀.le
      have : (0 : ℝ) ≤ 2 * δ * U.card := by positivity
      linarith
    · nlinarith [hchain, hpl, h]
  have h2 : (σ : ℝ) - δ * C.card ≤ 2 * δ * U.card / p := (le_div_iff₀ hp₀).2 hfinal
  have heq : 2 * δ / p * (U.card : ℝ) = 2 * δ * U.card / p := by ring
  linarith [h2, heq.le, heq.ge]

/-! ### Auxiliary identities -/

omit [DecidableEq α] in
/-- The `q`-weight of a uniform family. -/
lemma wt_unif_eq {t : ℕ} (q : ℝ) (𝓕 : Finset (Finset α)) :
    wt q (unif t 𝓕) = ((unif t 𝓕).card : ℝ) * q ^ t := by
  rw [wt, Finset.sum_congr rfl (fun E hE ↦ by rw [(mem_unif.1 hE).2]), Finset.sum_const,
    nsmul_eq_mul]

/-- Passing to minimal edges does not change the singleton edges, unless `∅` is an edge. -/
lemma sing_minl {𝓐 : Finset (Finset α)} (h : (∅ : Finset α) ∉ 𝓐) :
    sing C (minl 𝓐) = sing C 𝓐 := by
  ext v
  simp only [mem_sing, mem_minl]
  refine ⟨fun hv ↦ ⟨hv.1, hv.2.1⟩, fun hv ↦ ⟨hv.1, hv.2, fun F hF hFv ↦ ?_⟩⟩
  have : F.card < 1 := by
    rw [← Finset.card_singleton v]
    exact Finset.card_lt_card hFv
  have hF0 : F = ∅ := Finset.card_eq_zero.1 (by omega)
  exact h (hF0 ▸ hF)

/-- The empty set is not a reduced edge of an independent set. -/
lemma empty_notMem_sdiffEdges (hU : U ∈ indep C 𝓖) : (∅ : Finset α) ∉ sdiffEdges U 𝓖 := by
  intro h
  obtain ⟨E, hE, hEU⟩ := mem_sdiffEdges.1 h
  exact (mem_indep.1 hU).2 E hE (Finset.sdiff_eq_empty_iff_subset.1 hEU)

/-! ### The coefficient of the switching estimate -/

omit [DecidableEq α] in
/-- With `p = 32q` the coefficients produced by `switching`, summed over the edge sizes that a
single round removes, are at most `4 / 2 ^ k`. -/
lemma sum_coeff_le {k k' : ℕ} (hq₀ : 0 < q) (hpq : p = 32 * q)
    (hkk' : k' < k) (hd6 : 6 * (k - k') ≤ 3 * k + 3)
    (hnk : (C.card + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1)) :
    ∑ t ∈ Finset.Icc (k' + 1) k, (q / p) ^ (t - 1) * (((C.card + 1 : ℕ) : ℝ)) ^ (k - t)
      ≤ 4 / 2 ^ k := by
  have hqp : q / p = 1 / 32 := by rw [hpq]; field_simp
  set N : ℝ := ((C.card + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
    linarith
  set d := k - k' with hd
  have hd1 : 1 ≤ d := by omega
  have hterm : ∀ t ∈ Finset.Icc (k' + 1) k,
      (q / p) ^ (t - 1) * N ^ (k - t) ≤ (1 / 32 : ℝ) ^ k' * N ^ (d - 1) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
    rw [hqp]
    have h1 : ((1 : ℝ) / 32) ^ (t - 1) ≤ (1 / 32 : ℝ) ^ k' :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : N ^ (k - t) ≤ N ^ (d - 1) := pow_le_pow_right₀ hN1 (by omega)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hcard : (Finset.Icc (k' + 1) k).card = d := by
    rw [Nat.card_Icc]; omega
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm) ?_
  rw [hcard, nsmul_eq_mul]
  have hNd : N ^ (d - 1) ≤ (2 : ℝ) ^ (k - 1) := by
    have hcast : ((((C.card + 1) ^ (d - 1) : ℕ)) : ℝ) ≤ (((2 ^ (k - 1) : ℕ)) : ℝ) := by
      exact_mod_cast hnk
    rw [hN]
    push_cast at hcast ⊢
    exact hcast
  have hd2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have := Nat.lt_two_pow_self (n := d)
    exact_mod_cast this.le
  have h32 : ((1 : ℝ) / 32) ^ k' = 1 / 2 ^ (5 * k') := by
    rw [div_pow, one_pow, pow_mul]
    norm_num
  have hpos1 : (0 : ℝ) < 2 ^ (5 * k') := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [h32, le_div_iff₀ hpos2,
    show (d : ℝ) * (1 / 2 ^ (5 * k') * N ^ (d - 1)) * 2 ^ k
      = ((d : ℝ) * N ^ (d - 1) * 2 ^ k) / 2 ^ (5 * k') by ring, div_le_iff₀ hpos1]
  have hexp : d + (k - 1) + k ≤ 2 + 5 * k' := by omega
  calc (d : ℝ) * N ^ (d - 1) * 2 ^ k
      ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (k - 1) * 2 ^ k := by
        have hNpos : (0 : ℝ) ≤ N ^ (d - 1) := by positivity
        have h1 : (d : ℝ) * N ^ (d - 1) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (k - 1) :=
          mul_le_mul hd2 hNd hNpos (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
  _ = (2 : ℝ) ^ (d + (k - 1) + k) := by rw [pow_add, pow_add]
  _ ≤ (2 : ℝ) ^ (2 + 5 * k') := by
        exact pow_le_pow_right₀ (by norm_num) hexp
  _ = 4 * 2 ^ (5 * k') := by rw [pow_add]; norm_num

/-! ### One round of sprinkling -/

/-- **One round.** Under the hypotheses of Theorem E, and with `𝓖'` a family of surviving edges of
at most `k` vertices, there is a sample `X` for which the edges that survive with more than `k'`
vertices have small total `q`-weight, and which is itself not too large.

The two competing effects are balanced by the auxiliary weight `κ`: a large sample makes the
present round cheap but the later rounds expensive. -/
theorem exists_round (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hpq : p = 32 * q)
    (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) {k k' : ℕ} (hkk' : k' < k)
    (hd6 : 6 * (k - k') ≤ 3 * k + 3)
    (hnk : (C.card + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1))
    (h𝓖C : ∀ E ∈ 𝓖, E ⊆ C) (h𝓖2 : ∀ E ∈ 𝓖, 2 ≤ E.card)
    (hhc : ∀ L ∈ indep C 𝓖, (1 - δ) ^ L.card * p ^ L.card * prob p C (indep C 𝓖)
            ≤ prob p C {J ∈ indep C 𝓖 | L ⊆ J})
    (hU : U ∈ indep C 𝓖) {Ψ : ℝ} (hΨ : (U.card : ℝ) ≤ Ψ)
    (h𝓖'sub : 𝓖' ⊆ sdiffEdges U 𝓖) (h𝓖'k : ∀ E ∈ 𝓖', E.card ≤ k)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ X ∈ indep C (sdiffEdges U 𝓖),
      wt q {F ∈ refn X (sdiffEdges U 𝓖) 𝓖' | k' < F.card} + κ * X.card
        ≤ 4 / 2 ^ k * (q * (3 * δ * C.card + 2 * δ / p * Ψ)) + κ * (p * C.card) := by
  classical
  set 𝓚 := sdiffEdges U 𝓖 with h𝓚def
  have hUC : U ⊆ C := (mem_indep.1 hU).1
  have h𝓚C : ∀ E ∈ 𝓚, E ⊆ C := fun E hE ↦ subset_of_mem_sdiffEdges h𝓖C hE
  have hempty𝓚 : (∅ : Finset α) ∉ 𝓚 := empty_notMem_sdiffEdges hU
  have hIne : (indep C 𝓚).Nonempty := indep_nonempty hempty𝓚
  set Z := prob p C (indep C 𝓚) with hZdef
  have hZpos : 0 < Z := prob_pos hp₀ hp₁ hIne
  have hsumw : ∑ X ∈ indep C 𝓚, wgt p C X = Z := (prob_eq_sum_wgt p C _).symm
  set Icc' := Finset.Icc (k' + 1) k with hIcc
  -- every surviving edge that is kept has between `k' + 1` and `k` vertices
  have hcards : ∀ X : Finset α, ∀ F ∈ {F ∈ refn X 𝓚 𝓖' | k' < F.card}, F.card ∈ Icc' := by
    intro X F hF
    obtain ⟨hFr, hFk'⟩ := Finset.mem_filter.1 hF
    obtain ⟨-, F', hF', hFF'⟩ := mem_refn.1 hFr
    obtain ⟨E, hE, rfl⟩ := mem_sdiffEdges.1 (minl_subset hF')
    exact Finset.mem_Icc.2 ⟨hFk', (Finset.card_le_card hFF').trans
      ((Finset.card_le_card Finset.sdiff_subset).trans (h𝓖'k E hE))⟩
  -- the weight of the kept edges, split by size
  have hwt : ∀ X : Finset α, wt q {F ∈ refn X 𝓚 𝓖' | k' < F.card}
      = ∑ t ∈ Icc', (({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ) * q ^ t := by
    intro X
    rw [← sum_wt_unif Icc' (hcards X)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hunif : unif t {F ∈ refn X 𝓚 𝓖' | k' < F.card} = {F ∈ refn X 𝓚 𝓖' | F.card = t} := by
      obtain ⟨ht1, -⟩ := Finset.mem_Icc.1 ht
      ext F
      simp only [mem_unif, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hF, -⟩, hc⟩
        exact ⟨hF, hc⟩
      · rintro ⟨hF, hc⟩
        exact ⟨⟨hF, by omega⟩, hc⟩
    rw [wt_unif_eq, hunif]
  -- the singleton count after the round
  set S₁ := ∑ X ∈ indep C 𝓚, wgt p C X * (q * ((one (nextK X 𝓚)).card : ℝ)) with hS₁def
  have hS₁nonneg : 0 ≤ S₁ :=
    Finset.sum_nonneg fun X _ ↦ mul_nonneg (wgt_nonneg hp₀.le hp₁.le _ _) (by positivity)
  have hS₁le : S₁ ≤ q * (3 * δ * C.card + 2 * δ / p * Ψ) * Z := by
    have hpt : ∀ X ∈ indep C 𝓚, wgt p C X * (q * ((one (nextK X 𝓚)).card : ℝ))
        ≤ wgt p C X * (q * (δ * C.card + 2 * δ / p * Ψ + 2 * δ / p * X.card)) := by
      intro X hX
      have hXU : X ∪ U ∈ indep C 𝓖 := ((mem_indep_sdiffEdges hUC).1 hX).2
      have hUX : U ∪ X ∈ indep C 𝓖 := by rwa [Finset.union_comm] at hXU
      have hone : ((one (nextK X 𝓚)).card : ℝ) = ((sing C (sdiffEdges (U ∪ X) 𝓖)).card : ℝ) := by
        rw [card_one (fun E hE ↦ nextK_subset_ground h𝓚C hE), nextK, h𝓚def,
          sdiffEdges_sdiffEdges, sing_minl (empty_notMem_sdiffEdges hUX)]
      have hbound := card_sing_le hp₀ hp₁ hδ₀ hδ h𝓖2 hhc hUX
      have hcardU : ((U ∪ X).card : ℝ) ≤ Ψ + X.card := by
        have := Finset.card_union_le U X
        have h2 : ((U ∪ X).card : ℝ) ≤ (U.card : ℝ) + (X.card : ℝ) := by exact_mod_cast this
        linarith
      have hcoef : (0 : ℝ) ≤ 2 * δ / p := by positivity
      refine mul_le_mul_of_nonneg_left ?_ (wgt_nonneg hp₀.le hp₁.le _ _)
      refine mul_le_mul_of_nonneg_left ?_ hq₀.le
      rw [hone]
      calc ((sing C (sdiffEdges (U ∪ X) 𝓖)).card : ℝ)
          ≤ δ * C.card + 2 * δ / p * ((U ∪ X).card : ℝ) := hbound
        _ ≤ δ * C.card + 2 * δ / p * (Ψ + X.card) := by
            have := mul_le_mul_of_nonneg_left hcardU hcoef
            linarith
        _ = δ * C.card + 2 * δ / p * Ψ + 2 * δ / p * X.card := by ring
    have hexpand : ∑ X ∈ indep C 𝓚,
          wgt p C X * (q * (δ * C.card + 2 * δ / p * Ψ + 2 * δ / p * X.card))
        = q * (δ * C.card + 2 * δ / p * Ψ) * (∑ X ∈ indep C 𝓚, wgt p C X)
          + q * (2 * δ / p) * (∑ X ∈ indep C 𝓚, wgt p C X * X.card) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun X _ ↦ by ring
    have hcard := sum_card_wgt_le (p := p) hp₀.le hp₁ C 𝓚
    rw [← hZdef] at hcard
    have hqq : (0 : ℝ) ≤ q * (2 * δ / p) := by positivity
    calc S₁ ≤ ∑ X ∈ indep C 𝓚,
            wgt p C X * (q * (δ * C.card + 2 * δ / p * Ψ + 2 * δ / p * X.card)) :=
          Finset.sum_le_sum hpt
      _ = q * (δ * C.card + 2 * δ / p * Ψ) * (∑ X ∈ indep C 𝓚, wgt p C X)
          + q * (2 * δ / p) * (∑ X ∈ indep C 𝓚, wgt p C X * X.card) := hexpand
      _ ≤ q * (δ * C.card + 2 * δ / p * Ψ) * Z + q * (2 * δ / p) * (p * C.card * Z) := by
          rw [hsumw]
          have := mul_le_mul_of_nonneg_left hcard hqq
          linarith
      _ = q * (3 * δ * C.card + 2 * δ / p * Ψ) * Z := by field_simp; ring
  -- the switching estimate, size by size
  have hswitch : ∀ t ∈ Icc',
      ∑ X ∈ indep C 𝓚, wgt p C X * ((({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ) * q ^ t)
        ≤ (q / p) ^ (t - 1) * (((C.card + 1 : ℕ) : ℝ)) ^ (k - t) * S₁ := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
    have ht1' : 1 ≤ t := by omega
    have hsw := switching (C := C) (𝓚 := 𝓚) (𝓖' := 𝓖') (k := k) (t := t) hp₀ hp₁ hq₀.le
      h𝓚C h𝓖'sub h𝓖'k ht1'
    have hppos : (0 : ℝ) < p ^ (t - 1) := pow_pos hp₀ _
    have hDcard : (({T ∈ C.powerset | T.card ≤ k - t}).card : ℝ)
        ≤ (((C.card + 1 : ℕ) : ℝ)) ^ (k - t) := by
      have := card_filter_card_le C (k - t)
      calc (({T ∈ C.powerset | T.card ≤ k - t}).card : ℝ) ≤ (((C.card + 1) ^ (k - t) : ℕ) : ℝ) := by
            exact_mod_cast this
        _ = (((C.card + 1 : ℕ) : ℝ)) ^ (k - t) := by push_cast; ring
    have hrw : ∑ X ∈ indep C 𝓚,
        wgt p C X * ((({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ) * q ^ t)
        = ∑ X ∈ indep C 𝓚,
            wgt p C X * (q ^ t * (({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ)) :=
      Finset.sum_congr rfl fun X _ ↦ by ring
    rw [hrw]
    refine le_of_mul_le_mul_left ?_ hppos
    calc p ^ (t - 1) * ∑ X ∈ indep C 𝓚,
            wgt p C X * (q ^ t * (({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ))
        ≤ q ^ (t - 1) * (({T ∈ C.powerset | T.card ≤ k - t}).card : ℝ) * S₁ := hsw
      _ ≤ q ^ (t - 1) * ((((C.card + 1 : ℕ) : ℝ)) ^ (k - t)) * S₁ := by
          have : (0 : ℝ) ≤ q ^ (t - 1) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDcard this) hS₁nonneg
      _ = p ^ (t - 1) * ((q / p) ^ (t - 1) * (((C.card + 1 : ℕ) : ℝ)) ^ (k - t) * S₁) := by
          rw [div_pow]
          field_simp
  -- combine
  refine exists_le_of_sum_le hIne (fun i _ ↦ wgt_pos hp₀ hp₁ C i) ?_
  rw [hsumw]
  have hexp2 : ∑ X ∈ indep C 𝓚,
        wgt p C X * (wt q {F ∈ refn X 𝓚 𝓖' | k' < F.card} + κ * X.card)
      = (∑ t ∈ Icc', ∑ X ∈ indep C 𝓚,
          wgt p C X * ((({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ) * q ^ t))
        + κ * (∑ X ∈ indep C 𝓚, wgt p C X * X.card) := by
    have step1 : ∀ X : Finset α,
        wgt p C X * (wt q {F ∈ refn X 𝓚 𝓖' | k' < F.card} + κ * X.card)
        = (∑ t ∈ Icc', wgt p C X * ((({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ) * q ^ t))
          + κ * (wgt p C X * X.card) := by
      intro X
      rw [hwt X, mul_add, Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl (fun X (_ : X ∈ indep C 𝓚) ↦ step1 X), Finset.sum_add_distrib,
      Finset.sum_comm, ← Finset.mul_sum]
  rw [hexp2]
  have hpart1 : (∑ t ∈ Icc', ∑ X ∈ indep C 𝓚,
        wgt p C X * ((({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ) * q ^ t))
      ≤ 4 / 2 ^ k * (q * (3 * δ * C.card + 2 * δ / p * Ψ)) * Z := by
    calc (∑ t ∈ Icc', ∑ X ∈ indep C 𝓚,
            wgt p C X * ((({F ∈ refn X 𝓚 𝓖' | F.card = t}).card : ℝ) * q ^ t))
        ≤ ∑ t ∈ Icc', (q / p) ^ (t - 1) * (((C.card + 1 : ℕ) : ℝ)) ^ (k - t) * S₁ :=
          Finset.sum_le_sum hswitch
      _ = (∑ t ∈ Icc', (q / p) ^ (t - 1) * (((C.card + 1 : ℕ) : ℝ)) ^ (k - t)) * S₁ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (4 / 2 ^ k) * S₁ :=
          mul_le_mul_of_nonneg_right (sum_coeff_le hq₀ hpq hkk' hd6 hnk) hS₁nonneg
      _ ≤ (4 / 2 ^ k) * (q * (3 * δ * C.card + 2 * δ / p * Ψ) * Z) :=
          mul_le_mul_of_nonneg_left hS₁le (by positivity)
      _ = 4 / 2 ^ k * (q * (3 * δ * C.card + 2 * δ / p * Ψ)) * Z := by ring
  have hpart2 : κ * (∑ X ∈ indep C 𝓚, wgt p C X * X.card) ≤ κ * (p * C.card) * Z := by
    have := sum_card_wgt_le (p := p) hp₀.le hp₁ C 𝓚
    rw [← hZdef] at this
    calc κ * (∑ X ∈ indep C 𝓚, wgt p C X * X.card) ≤ κ * (p * C.card * Z) :=
          mul_le_mul_of_nonneg_left this hκ
      _ = κ * (p * C.card) * Z := by ring
  calc _ ≤ 4 / 2 ^ k * (q * (3 * δ * C.card + 2 * δ / p * Ψ)) * Z + κ * (p * C.card) * Z :=
        add_le_add hpart1 hpart2
    _ = Z * (4 / 2 ^ k * (q * (3 * δ * C.card + 2 * δ / p * Ψ)) + κ * (p * C.card)) := by ring

end HypergraphContainers.Sprinkle
