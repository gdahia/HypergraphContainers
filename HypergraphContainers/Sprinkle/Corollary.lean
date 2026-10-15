/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Sprinkle.Cover

/-!
# A hypergraph with no small cover has few independent sets

This file derives, from the cover container lemma with logarithmic dependence on the uniformity
(`HypergraphContainers.Sprinkle.exists_containers_cover_finset`), the probabilistic corollary
that a hypergraph all of whose covers are heavy is very unlikely to be independent in the
`p`-random subset of its vertex set.

Explicitly, if every cover of `𝓗₀` by nonempty sets has `q`-weight at least `2δq|V|`, and `q` is
small enough compared with `δ² p / (log |V|)²`, then `ℙ(V_p ∈ ℐ(𝓗₀)) ≤ exp(-δp|V|/2)`.

The proof has three steps.

* Every container is *small*: a container `C` comes with a cover `𝓕` of the edges inside `C` of
  weight at most `δq|C|`, and adjoining the singletons outside `C` turns `𝓕` into a cover of the
  whole of `𝓗₀`, of weight at most `δq|V| + q|V ∖ C|`. The hypothesis forces `δ|V| ≤ |V ∖ C|`.
* The events `{S ⊆ V_p ⊆ f S}`, for `S` a fingerprint, cover the event `{V_p ∈ ℐ(𝓗₀)}`, and each
  has probability `p^{|S|} (1-p)^{|V ∖ f S|} ≤ exp(-δp|V|)`.
* There are at most `(|V| + 1) ^ (640 m q |V| / δ)` fingerprints, and the hypothesis on `q` makes
  this at most `exp(δp|V|/2)`.

## Main results

* `HypergraphContainers.Sprinkle.prob_indep_le_exp`.
-/

@[expose] public section

open Finset

namespace HypergraphContainers.Sprinkle

open HypergraphContainers

variable {α : Type*} [DecidableEq α]

/-! ### Two auxiliary computations -/

/-- The `q`-weight of a family of singletons. -/
lemma wt_image_singleton (q : ℝ) (W : Finset α) :
    wt q (W.image (fun u ↦ ({u} : Finset α))) = q * W.card := by
  rw [wt, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
  simp only [Finset.card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The probability that the `p`-random subset of `V` contains `S` and is contained in `C`. -/
lemma prob_sandwich_le {V C S : Finset α} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hCV : C ⊆ V) :
    prob p V {J ∈ V.powerset | S ⊆ J ∧ J ⊆ C} ≤ p ^ S.card * (1 - p) ^ (V \ C).card := by
  classical
  have h1p : (0 : ℝ) ≤ 1 - p := by linarith
  by_cases hSC : S ⊆ C
  · have hset : {J ∈ V.powerset | S ⊆ J ∧ J ⊆ C}
        = {J ∈ indep C (∅ : Finset (Finset α)) | S ⊆ J} := by
      rw [indep_empty]
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨-, hSJ, hJC⟩
        exact ⟨hJC, hSJ⟩
      · rintro ⟨hJC, hSJ⟩
        exact ⟨hJC.trans hCV, hSJ, hJC⟩
    have hall : ∀ J ∈ {J ∈ indep C (∅ : Finset (Finset α)) | S ⊆ J}, J ⊆ C :=
      fun J hJ ↦ (mem_indep.1 (Finset.mem_filter.1 hJ).1).1
    rw [hset, prob_eq_pow_mul_prob hCV hall p, prob_indep_sdiffEdges hSC p ∅]
    simp only [sdiffEdges, Finset.image_empty, indep_empty, prob_powerset, mul_one]
    exact le_of_eq (by ring)
  · have hempty : {J ∈ V.powerset | S ⊆ J ∧ J ⊆ C} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro J hJ
      obtain ⟨-, hSJ, hJC⟩ := Finset.mem_filter.1 hJ
      exact hSC (hSJ.trans hJC)
    rw [hempty, prob_empty]
    positivity

/-! ### The corollary -/

/-- **A hypergraph with no light cover is rarely independent.**

Let `𝓗₀` be a family of rank at most `r` on a finite set `V`, let `0 < q < δ < 1/2` and
`0 < p < 1`, and suppose that

* every cover of `𝓗₀` by nonempty subsets of `V` has `q`-weight at least `2δq|V|`, and
* `10000 q (1 + log |V|)² (1 + log r) ≤ pδ²`.

Then `ℙ(V_p ∈ ℐ(𝓗₀)) ≤ exp(-δp|V|/2)`.

The polylogarithmic factor in the second hypothesis comes from the fingerprint bound of
`exists_containers_cover_finset`. -/
theorem prob_indep_le_exp {V : Finset α} {𝓗₀ : Finset (Finset α)} {r : ℕ} {p q δ : ℝ}
    (hsub : ∀ E ∈ 𝓗₀, E ⊆ V) (hrank : ∀ E ∈ 𝓗₀, E.card ≤ r)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2)
    (hq : 10000 * q * (1 + Real.log V.card) ^ 2 * (1 + Real.log r) ≤ p * δ ^ 2)
    (hcov : ∀ 𝓖 : Finset (Finset α), (∀ E ∈ 𝓖, E ⊆ V) → (∀ E ∈ 𝓖, E.Nonempty) →
      (∀ F ∈ 𝓗₀, ∃ E ∈ 𝓖, E ⊆ F) → 2 * δ * q * V.card ≤ wt q 𝓖) :
    prob p V (indep V 𝓗₀) ≤ Real.exp (-(δ * p * V.card / 2)) := by
  classical
  have hδ₀ : 0 < δ := hq₀.trans hqδ
  have h1p : (0 : ℝ) ≤ 1 - p := by linarith
  have hn0 : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
  have hA1 : (1 : ℝ) ≤ 1 + Real.log V.card := one_le_one_add_log _
  have hB1 : (1 : ℝ) ≤ 1 + Real.log r := one_le_one_add_log _
  obtain ⟨𝒮, g, f, hmain, hrest⟩ :=
    exists_containers_cover_finset hsub hrank hq₀ hqδ hδ
  set T : ℝ := 640 * (roundCount V.card r) * q * V.card / δ with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  -- Step 1: every container misses at least `δ|V|` vertices
  have hmiss : ∀ S ∈ 𝒮, δ * V.card ≤ (((V \ f S).card : ℕ) : ℝ) := by
    intro S hS
    obtain ⟨hSV, hfSV, -, 𝓕, h𝓕sub, h𝓕cov, h𝓕wt⟩ := hrest S hS
    set 𝓖 : Finset (Finset α) := 𝓕 ∪ (V \ f S).image (fun u ↦ ({u} : Finset α)) with h𝓖
    have hmem : ∀ E ∈ 𝓖, E ⊆ V ∧ E.Nonempty := by
      intro E hE
      rcases Finset.mem_union.1 hE with h | h
      · exact ⟨(h𝓕sub E h).1.trans hfSV, (h𝓕sub E h).2⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
        exact ⟨Finset.singleton_subset_iff.2 (Finset.mem_sdiff.1 hu).1, Finset.singleton_nonempty u⟩
    have hcover : ∀ F ∈ 𝓗₀, ∃ E ∈ 𝓖, E ⊆ F := by
      intro F hF
      by_cases hFC : F ⊆ f S
      · obtain ⟨E, hE, hEF⟩ := h𝓕cov F hF hFC
        exact ⟨E, Finset.mem_union_left _ hE, hEF⟩
      · obtain ⟨u, huF, huC⟩ : ∃ u ∈ F, u ∉ f S := by
          by_contra hcon
          push Not at hcon
          exact hFC hcon
        exact ⟨{u}, Finset.mem_union_right _ (Finset.mem_image.2
          ⟨u, Finset.mem_sdiff.2 ⟨hsub F hF huF, huC⟩, rfl⟩),
          Finset.singleton_subset_iff.2 huF⟩
    have hwt : wt q 𝓖 ≤ δ * q * (f S).card + q * ((V \ f S).card : ℝ) := by
      refine (wt_union_le hq₀.le _ _).trans ?_
      rw [wt_image_singleton]
      linarith [h𝓕wt]
    have hle := hcov 𝓖 (fun E hE ↦ (hmem E hE).1) (fun E hE ↦ (hmem E hE).2) hcover
    have hcardC : ((f S).card : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hfSV
    have hδC : δ * q * ((f S).card : ℝ) ≤ δ * q * V.card :=
      mul_le_mul_of_nonneg_left hcardC (by positivity)
    nlinarith [hle, hwt, hδC, hq₀]
  -- Step 2: the sandwich events cover the independence event
  set Ev : Finset α → Finset (Finset α) := fun S ↦ {J ∈ V.powerset | S ⊆ J ∧ J ⊆ f S} with hEv
  have hsubset : indep V 𝓗₀ ⊆ 𝒮.biUnion Ev := by
    intro I hI
    obtain ⟨hIV, hIind⟩ := mem_indep.1 hI
    obtain ⟨hgS, hgI, hIf⟩ := hmain I hIV hIind
    exact Finset.mem_biUnion.2 ⟨g I, hgS,
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIV, hgI, hIf⟩⟩
  -- Step 3: each event is exponentially small
  have hterm : ∀ S ∈ 𝒮, prob p V (Ev S) ≤ Real.exp (-(p * (δ * V.card))) := by
    intro S hS
    obtain ⟨hSV, hfSV, -⟩ := hrest S hS
    have h1 : prob p V (Ev S) ≤ p ^ S.card * (1 - p) ^ (V \ f S).card :=
      prob_sandwich_le hp₀ hp₁ hfSV
    have h2 : p ^ S.card ≤ 1 := pow_le_one₀ hp₀.le hp₁.le
    have h3 : (1 - p) ^ (V \ f S).card ≤ Real.exp (-(p * ((V \ f S).card : ℝ))) := by
      have hstep : (1 : ℝ) - p ≤ Real.exp (-p) := by
        have := Real.add_one_le_exp (-p)
        linarith
      calc (1 - p) ^ (V \ f S).card ≤ Real.exp (-p) ^ (V \ f S).card :=
            pow_le_pow_left₀ h1p hstep _
        _ = Real.exp (-(p * ((V \ f S).card : ℝ))) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    have h4 : Real.exp (-(p * ((V \ f S).card : ℝ))) ≤ Real.exp (-(p * (δ * V.card))) := by
      refine Real.exp_le_exp.2 ?_
      have := hmiss S hS
      nlinarith [hp₀]
    have hnn : (0 : ℝ) ≤ (1 - p) ^ (V \ f S).card := by positivity
    calc prob p V (Ev S) ≤ p ^ S.card * (1 - p) ^ (V \ f S).card := h1
      _ ≤ 1 * (1 - p) ^ (V \ f S).card := mul_le_mul_of_nonneg_right h2 hnn
      _ = (1 - p) ^ (V \ f S).card := one_mul _
      _ ≤ Real.exp (-(p * ((V \ f S).card : ℝ))) := h3
      _ ≤ _ := h4
  -- Step 4: count the fingerprints
  have h𝒮sub : 𝒮 ⊆ {S ∈ V.powerset | S.card ≤ ⌊T⌋₊} := by
    intro S hS
    obtain ⟨hSV, -, hcard, -⟩ := hrest S hS
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSV, Nat.le_floor hcard⟩
  have hcard𝒮 : (𝒮.card : ℝ) ≤ ((V.card + 1 : ℕ) : ℝ) ^ ⌊T⌋₊ := by
    have h1 : 𝒮.card ≤ (V.card + 1) ^ ⌊T⌋₊ :=
      (Finset.card_le_card h𝒮sub).trans (card_filter_card_le V _)
    exact_mod_cast h1
  -- the arithmetic: the fingerprints cost at most `exp(δp|V|/2)`
  have hlogn : Real.log ((V.card : ℝ) + 1) ≤ 1 + Real.log V.card := log_succ_le _
  have hlogn0 : (0 : ℝ) ≤ Real.log ((V.card : ℝ) + 1) :=
    Real.log_nonneg (by linarith)
  have hround := roundCount_le V.card r
  have hTle : T ≤ 4480 * q * (1 + Real.log V.card) * (1 + Real.log r) * V.card / δ := by
    rw [hT, div_le_div_iff_of_pos_right hδ₀]
    have hqn : (0 : ℝ) ≤ q * V.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hround hqn, hq₀.le, hn0]
  have hkey : T * Real.log ((V.card : ℝ) + 1) ≤ p * δ * V.card / 2 := by
    have hstep1 : T * Real.log ((V.card : ℝ) + 1)
        ≤ (4480 * q * (1 + Real.log V.card) * (1 + Real.log r) * V.card / δ)
          * (1 + Real.log V.card) := by
      have hmid : T * Real.log ((V.card : ℝ) + 1) ≤ T * (1 + Real.log V.card) :=
        mul_le_mul_of_nonneg_left hlogn hT0
      refine hmid.trans (mul_le_mul_of_nonneg_right hTle (by linarith))
    refine hstep1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ₀]
    have hexp : 4480 * q * (1 + Real.log V.card) ^ 2 * (1 + Real.log r)
        ≤ p * δ ^ 2 * (4480 / 10000) := by linarith [hq]
    have hmul := mul_le_mul_of_nonneg_right hexp hn0
    have hpos : (0 : ℝ) ≤ p * δ ^ 2 * V.card := by positivity
    linarith [hmul, hpos]
  -- assemble
  have hfinal : ((V.card + 1 : ℕ) : ℝ) ^ ⌊T⌋₊ * Real.exp (-(p * (δ * V.card)))
      ≤ Real.exp (-(δ * p * V.card / 2)) := by
    have hn1 : (0 : ℝ) < (V.card : ℝ) + 1 := by linarith
    have hpow : ((V.card + 1 : ℕ) : ℝ) ^ ⌊T⌋₊
        = Real.exp ((⌊T⌋₊ : ℝ) * Real.log ((V.card : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log hn1]
      push_cast
      ring
    rw [hpow, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hfloor : ((⌊T⌋₊ : ℕ) : ℝ) ≤ T := Nat.floor_le hT0
    have : ((⌊T⌋₊ : ℕ) : ℝ) * Real.log ((V.card : ℝ) + 1) ≤ T * Real.log ((V.card : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hfloor hlogn0
    linarith [hkey]
  calc prob p V (indep V 𝓗₀) ≤ prob p V (𝒮.biUnion Ev) := prob_mono hp₀.le hp₁.le hsubset
    _ ≤ ∑ S ∈ 𝒮, prob p V (Ev S) := prob_biUnion_le hp₀.le hp₁.le _ _
    _ ≤ ∑ _S ∈ 𝒮, Real.exp (-(p * (δ * V.card))) := Finset.sum_le_sum hterm
    _ = (𝒮.card : ℝ) * Real.exp (-(p * (δ * V.card))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((V.card + 1 : ℕ) : ℝ) ^ ⌊T⌋₊ * Real.exp (-(p * (δ * V.card))) :=
        mul_le_mul_of_nonneg_right hcard𝒮 (Real.exp_pos _).le
    _ ≤ Real.exp (-(δ * p * V.card / 2)) := hfinal

end HypergraphContainers.Sprinkle
