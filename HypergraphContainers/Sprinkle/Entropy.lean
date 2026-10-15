/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Sprinkle.Prob
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The density of a decreasing family bounds its probability from below

This file proves Proposition 2.2 of Campos and Samotij, *Towards an optimal hypergraph container
lemma* ([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)):
for a decreasing family `𝓘` of subsets of a finite set `C` and `p ∈ (0, 1)`,
`log ℙ(C_p ∈ 𝓘) ≥ (|C| - 𝔼[|C_p| | C_p ∈ 𝓘] / p) · log(1 - p)`.

In words: if the `p`-random subset of `C`, conditioned on lying in `𝓘`, is nearly as large as it
would be unconditionally, then it lies in `𝓘` with high probability. This is what turns the
*hardcore* condition of Theorem E — every vertex is retained with conditional probability at least
`(1 - δ)p` — into a lower bound `(1 - p) ^ (δ|C|)` on the probability of independence.

## Implementation notes

The statement is used in the cleared-denominator form
`(|C| · p · ℙ - 𝔼) · log(1 - p) ≤ p · ℙ · log ℙ`, which is what `log_mul_prob_ge` proves.

The proof is by induction on `C`. Splitting on whether a vertex `v` is sampled writes
`ℙ = A + B` with `A = (1-p)·ℙ₀` and `B = p·ℙ₁` the contributions of the two cases, and the identity

`(A + B) log (A + B) = A log A + B log B + (A + B) · H(B / (A + B))`

reduces the induction step to the fact that `H(u)/u` is nonincreasing, where `H` is the binary
entropy. That in turn is concavity of `H` together with `H 0 = 0`: `u ≤ p` gives
`u · H p ≤ p · H u`. Since `𝓘` is decreasing one has `ℙ₁ ≤ ℙ₀`, which is exactly the hypothesis
`B / (A + B) ≤ p` needed to apply it.

## Main results

* `HypergraphContainers.Sprinkle.log_mul_prob_ge` : Proposition 2.2.
The downstream lower bound on the independence probability is derived in
`HypergraphContainers.Sprinkle.card_sing_le`.
-/

@[expose] public section

open Finset

namespace HypergraphContainers.Sprinkle

open HypergraphContainers

variable {α : Type*} [DecidableEq α] {p : ℝ} {C : Finset α} {𝓘 : Finset (Finset α)}

/-! ### Two facts about the binary entropy -/

/-- Since the binary entropy is concave and vanishes at `0`, the ratio `H u / u` is
nonincreasing. -/
lemma mul_binEntropy_le {u : ℝ} (hu₀ : 0 ≤ u) (hup : u ≤ p) (hp₁ : p ≤ 1) :
    u * Real.binEntropy p ≤ p * Real.binEntropy u := by
  rcases eq_or_lt_of_le hu₀ with h | hu
  · simp [← h]
  have hp₀ : 0 < p := hu.trans_le hup
  have hconv := Real.strictConcave_binEntropy.concaveOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmemp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.le, hp₁⟩
  have hb : 0 ≤ u / p := div_nonneg hu₀ hp₀.le
  have ha : 0 ≤ 1 - u / p := by
    have : u / p ≤ 1 := (div_le_one hp₀).2 hup
    linarith
  have hab : (1 - u / p) + u / p = 1 := by ring
  have := hconv.2 hmem0 hmemp ha hb hab
  simp only [smul_eq_mul, Real.binEntropy_zero, mul_zero, zero_add] at this
  rw [div_mul_cancel₀ _ hp₀.ne'] at this
  calc u * Real.binEntropy p = p * (u / p * Real.binEntropy p) := by
        field_simp
    _ ≤ p * Real.binEntropy u := by exact mul_le_mul_of_nonneg_left this hp₀.le

/-- Splitting `A + B` into its two parts costs exactly the binary entropy of the split. -/
lemma add_mul_log_add {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (A + B) * Real.log (A + B)
      = A * Real.log A + B * Real.log B + (A + B) * Real.binEntropy (B / (A + B)) := by
  have hZ : (0 : ℝ) < A + B := by linarith
  have h1 : 1 - B / (A + B) = A / (A + B) := by
    field_simp
    ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [h1, Real.log_div hB.ne' hZ.ne', Real.log_div hA.ne' hZ.ne']
  field_simp
  all_goals ring

/-! ### The two halves of a family along a vertex -/

section Split

variable {v : α} {C' : Finset α}

/-- The weight of a set avoiding a fresh vertex. -/
lemma wgt_insert_of_notMem (hv : v ∉ C') {J : Finset α} (_hJ : J ⊆ C') (hvJ : v ∉ J) :
    wgt p (insert v C') J = (1 - p) * wgt p C' J := by
  have hsdiff : insert v C' \ J = insert v (C' \ J) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hx | hx, hxJ⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx, hxJ⟩
    · rintro (rfl | ⟨hx, hxJ⟩)
      · exact ⟨Or.inl rfl, hvJ⟩
      · exact ⟨Or.inr hx, hxJ⟩
  have hvnot : v ∉ C' \ J := fun h ↦ hv (Finset.mem_sdiff.1 h).1
  simp only [wgt, hsdiff, Finset.card_insert_of_notMem hvnot]
  ring

/-- The weight of a set containing a fresh vertex. -/
lemma wgt_insert_of_mem (hv : v ∉ C') {J : Finset α} (_hJ : J ⊆ insert v C')
    (hvJ : v ∈ J) :
    wgt p (insert v C') J = p * wgt p C' (J.erase v) := by
  have hcard : J.card = (J.erase v).card + 1 := by
    have h1 : 1 ≤ J.card := Finset.card_pos.2 ⟨v, hvJ⟩
    rw [Finset.card_erase_of_mem hvJ]
    omega
  have hsdiff : insert v C' \ J = C' \ J.erase v := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_and]
    constructor
    · rintro ⟨hx | hx, hxJ⟩
      · exact absurd (hx ▸ hvJ) hxJ
      · exact ⟨hx, fun _ ↦ hxJ⟩
    · rintro ⟨hx, hxJ⟩
      refine ⟨Or.inr hx, fun hxJ' ↦ ?_⟩
      by_cases hxv : x = v
      · exact hv (hxv ▸ hx)
      · exact hxJ hxv hxJ'
  simp only [wgt, hsdiff, hcard]
  ring

end Split

/-! ### Proposition 2.2 -/

/-- A nonempty family closed under removing an element contains the empty set. -/
lemma empty_mem_of_erase_closed {𝓙 : Finset (Finset α)}
    (hd : ∀ J ∈ 𝓙, ∀ u ∈ J, J.erase u ∈ 𝓙) :
    ∀ (n : ℕ) (J : Finset α), J.card = n → J ∈ 𝓙 → ∅ ∈ 𝓙 := by
  intro n
  induction n with
  | zero =>
    intro J hJc hJ
    rwa [Finset.card_eq_zero.1 hJc] at hJ
  | succ n ihn =>
    intro J hJc hJ
    obtain ⟨u, hu⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    have hc : (J.erase u).card = n := by
      have := Finset.card_erase_of_mem hu
      omega
    exact ihn (J.erase u) hc (hd J hJ u hu)

/-- **Proposition 2.2 of Campos–Samotij.** For a decreasing family `𝓘` of subsets of a finite set
`C`, `log ℙ(C_p ∈ 𝓘) ≥ (|C| - 𝔼[|C_p| ; C_p ∈ 𝓘] / (p · ℙ(C_p ∈ 𝓘))) · log(1 - p)`, written here
with the denominator cleared. -/
theorem log_mul_prob_ge (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ (C : Finset α) (𝓘 : Finset (Finset α)), (∀ J ∈ 𝓘, J ⊆ C) →
      (∀ J ∈ 𝓘, ∀ v ∈ J, J.erase v ∈ 𝓘) → ∅ ∈ 𝓘 →
      ((C.card : ℝ) * (p * prob p C 𝓘) - ∑ J ∈ 𝓘, wgt p C J * J.card) * Real.log (1 - p)
        ≤ (p * prob p C 𝓘) * Real.log (prob p C 𝓘) := by
  classical
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro 𝓘 hsub _ hne
    have h𝓘 : 𝓘 = {∅} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hne, fun J hJ ↦ ?_⟩
      exact Finset.subset_empty.1 (hsub J hJ)
    subst h𝓘
    simp [prob_eq_sum_wgt, wgt]
  | @insert v C' hv ih =>
    intro 𝓘 hsub hdown hne
    set 𝓘₀ : Finset (Finset α) := {J ∈ 𝓘 | v ∉ J} with h𝓘₀
    set 𝓘v : Finset (Finset α) := {J ∈ 𝓘 | v ∈ J} with h𝓘v
    set 𝓘₁ : Finset (Finset α) := 𝓘v.image (fun J ↦ J.erase v) with h𝓘₁
    -- basic structure of the two halves
    have h0sub : ∀ J ∈ 𝓘₀, J ⊆ C' := by
      intro J hJ
      obtain ⟨hJ𝓘, hvJ⟩ := Finset.mem_filter.1 hJ
      intro x hx
      rcases Finset.mem_insert.1 (hsub J hJ𝓘 hx) with rfl | hx'
      · exact absurd hx hvJ
      · exact hx'
    have h0down : ∀ J ∈ 𝓘₀, ∀ u ∈ J, J.erase u ∈ 𝓘₀ := by
      intro J hJ u hu
      obtain ⟨hJ𝓘, hvJ⟩ := Finset.mem_filter.1 hJ
      exact Finset.mem_filter.2 ⟨hdown J hJ𝓘 u hu, fun h ↦ hvJ (Finset.mem_of_mem_erase h)⟩
    have h0ne : ∅ ∈ 𝓘₀ := Finset.mem_filter.2 ⟨hne, Finset.notMem_empty v⟩
    have h1mem : ∀ K, K ∈ 𝓘₁ ↔ ∃ J ∈ 𝓘, v ∈ J ∧ J.erase v = K := by
      intro K
      simp only [h𝓘₁, h𝓘v, Finset.mem_image, Finset.mem_filter]
      tauto
    have h1sub : ∀ K ∈ 𝓘₁, K ⊆ C' := by
      intro K hK
      obtain ⟨J, hJ, hvJ, rfl⟩ := (h1mem K).1 hK
      intro x hx
      obtain ⟨hxv, hxJ⟩ := Finset.mem_erase.1 hx
      rcases Finset.mem_insert.1 (hsub J hJ hxJ) with rfl | hx'
      · exact absurd rfl hxv
      · exact hx'
    have h1down : ∀ K ∈ 𝓘₁, ∀ u ∈ K, K.erase u ∈ 𝓘₁ := by
      intro K hK u hu
      obtain ⟨J, hJ, hvJ, rfl⟩ := (h1mem K).1 hK
      obtain ⟨huv, huJ⟩ := Finset.mem_erase.1 hu
      refine (h1mem _).2 ⟨J.erase u, hdown J hJ u huJ,
        Finset.mem_erase.2 ⟨fun h ↦ huv h.symm, hvJ⟩, ?_⟩
      rw [Finset.erase_right_comm]
    have h1ne : ∀ K ∈ 𝓘₁, K ∈ 𝓘₀ := by
      intro K hK
      obtain ⟨J, hJ, hvJ, rfl⟩ := (h1mem K).1 hK
      exact Finset.mem_filter.2 ⟨hdown J hJ v hvJ, Finset.notMem_erase v J⟩
    -- abbreviations
    set Z := prob p (insert v C') 𝓘 with hZdef
    set Z₀ := prob p C' 𝓘₀ with hZ₀def
    set Z₁ := prob p C' 𝓘₁ with hZ₁def
    set M := ∑ J ∈ 𝓘, wgt p (insert v C') J * J.card with hMdef
    set M₀ := ∑ J ∈ 𝓘₀, wgt p C' J * J.card with hM₀def
    set M₁ := ∑ K ∈ 𝓘₁, wgt p C' K * K.card with hM₁def
    have herase_inj : ∀ J ∈ 𝓘v, ∀ K ∈ 𝓘v, J.erase v = K.erase v → J = K := by
      intro J hJ K hK h
      obtain ⟨-, hvJ⟩ := Finset.mem_filter.1 hJ
      obtain ⟨-, hvK⟩ := Finset.mem_filter.1 hK
      rw [← Finset.insert_erase hvJ, ← Finset.insert_erase hvK]
      exact congrArg (insert v) h
    -- the probability splits
    have hZ : Z = (1 - p) * Z₀ + p * Z₁ := by
      rw [hZdef, prob_eq_sum_wgt, ← Finset.sum_filter_add_sum_filter_not 𝓘 (fun J ↦ v ∉ J)]
      have hfil : {J ∈ 𝓘 | ¬ v ∉ J} = 𝓘v := by
        rw [h𝓘v]
        exact Finset.filter_congr fun J _ ↦ by simp
      rw [hfil, hZ₀def, hZ₁def, prob_eq_sum_wgt, prob_eq_sum_wgt, h𝓘₁,
        Finset.sum_image herase_inj, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun J hJ ↦
          wgt_insert_of_notMem hv (h0sub J hJ) (Finset.mem_filter.1 hJ).2
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        obtain ⟨hJ𝓘, hvJ⟩ := Finset.mem_filter.1 hJ
        exact wgt_insert_of_mem hv (hsub J hJ𝓘) hvJ
    have hM : M = (1 - p) * M₀ + p * (M₁ + Z₁) := by
      rw [hMdef, ← Finset.sum_filter_add_sum_filter_not 𝓘 (fun J ↦ v ∉ J)]
      have hfil : {J ∈ 𝓘 | ¬ v ∉ J} = 𝓘v := by
        rw [h𝓘v]
        exact Finset.filter_congr fun J _ ↦ by simp
      rw [hfil, hM₀def, hM₁def, hZ₁def, prob_eq_sum_wgt, h𝓘₁,
        Finset.sum_image herase_inj, Finset.sum_image herase_inj, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun J hJ ↦ by
          rw [wgt_insert_of_notMem hv (h0sub J hJ) (Finset.mem_filter.1 hJ).2]
          ring
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        obtain ⟨hJ𝓘, hvJ⟩ := Finset.mem_filter.1 hJ
        have hcard : (J.card : ℝ) = ((J.erase v).card : ℝ) + 1 := by
          have h1 : 1 ≤ J.card := Finset.card_pos.2 ⟨v, hvJ⟩
          rw [Finset.card_erase_of_mem hvJ]
          have : J.card - 1 + 1 = J.card := by omega
          push_cast [Nat.cast_sub h1]
          ring
        rw [wgt_insert_of_mem hv (hsub J hJ𝓘) hvJ, hcard]
        ring
    -- positivity
    have hZ₀pos : 0 < Z₀ := prob_pos hp₀ hp₁ ⟨∅, h0ne⟩
    have hZ₁nonneg : 0 ≤ Z₁ := prob_nonneg hp₀.le hp₁.le _ _
    have hZ₁le : Z₁ ≤ Z₀ := prob_mono hp₀.le hp₁.le h1ne
    have hZpos : 0 < Z := by rw [hZ]; nlinarith
    have hℓ : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    have hcard : ((insert v C').card : ℝ) = (C'.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hv]
      push_cast
      ring
    have hih₀ := ih 𝓘₀ h0sub h0down h0ne
    rw [hcard]
    rcases eq_or_lt_of_le hZ₁nonneg with hz1 | hz1
    · -- the extra vertex is never sampled
      have h𝓘₁empty : 𝓘₁ = ∅ := by
        by_contra hne'
        exact absurd hz1.symm (prob_pos hp₀ hp₁ (Finset.nonempty_iff_ne_empty.2 hne')).ne'
      have hM₁ : M₁ = 0 := by rw [hM₁def, h𝓘₁empty, Finset.sum_empty]
      have hZeq : Z = (1 - p) * Z₀ := by rw [hZ, ← hz1]; ring
      have hMeq : M = (1 - p) * M₀ := by rw [hM, hM₁, ← hz1]; ring
      rw [hZeq, hMeq, Real.log_mul (by linarith) hZ₀pos.ne']
      nlinarith [hih₀, hℓ, hZ₀pos, sub_pos.2 hp₁]
    · -- both branches occur
      have h1empty : ∅ ∈ 𝓘₁ := by
        obtain ⟨K, hK⟩ : 𝓘₁.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hcon
          rw [hZ₁def, hcon, prob_empty] at hz1
          exact lt_irrefl 0 hz1
        exact empty_mem_of_erase_closed h1down K.card K rfl hK
      have hih₁ := ih 𝓘₁ h1sub h1down h1empty
      set A := (1 - p) * Z₀ with hA
      set B := p * Z₁ with hB
      have hApos : 0 < A := by rw [hA]; exact mul_pos (by linarith) hZ₀pos
      have hBpos : 0 < B := by rw [hB]; exact mul_pos hp₀ hz1
      have hZAB : Z = A + B := hZ
      have hABpos : (0 : ℝ) < A + B := by linarith
      have hu : B / (A + B) ≤ p := by
        rw [div_le_iff₀ hABpos, hA, hB]
        have hpp : (0 : ℝ) ≤ p * (1 - p) := mul_nonneg hp₀.le (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hZ₁le hpp]
      have hent := mul_binEntropy_le (u := B / (A + B))
        (div_nonneg hBpos.le hABpos.le) hu hp₁.le
      have hlogA : Real.log A = Real.log (1 - p) + Real.log Z₀ :=
        Real.log_mul (by linarith) hZ₀pos.ne'
      have hlogB : Real.log B = Real.log p + Real.log Z₁ := Real.log_mul hp₀.ne' hz1.ne'
      have hbinp : Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
        ring
      have hentZ : Z₁ * Real.binEntropy p ≤ (A + B) * Real.binEntropy (B / (A + B)) := by
        have hmul := mul_le_mul_of_nonneg_left hent (div_pos hABpos hp₀).le
        calc Z₁ * Real.binEntropy p
            = (A + B) / p * (B / (A + B) * Real.binEntropy p) := by
              rw [hB]; field_simp
          _ ≤ (A + B) / p * (p * Real.binEntropy (B / (A + B))) := hmul
          _ = (A + B) * Real.binEntropy (B / (A + B)) := by field_simp
      have hlogsplit : (A + B) * Real.log (A + B)
          = A * (Real.log (1 - p) + Real.log Z₀) + B * (Real.log p + Real.log Z₁)
            + (A + B) * Real.binEntropy (B / (A + B)) := by
        rw [add_mul_log_add hApos hBpos, hlogA, hlogB]
      rw [hZAB]
      have expand : p * (A + B) * Real.log (A + B)
          = p * A * Real.log (1 - p) + (1 - p) * (p * Z₀ * Real.log Z₀)
            + p * (p * Z₁ * Real.log Z₁) + p * B * Real.log p
            + p * ((A + B) * Real.binEntropy (B / (A + B))) := by
        rw [hA, hB] at hlogsplit ⊢
        linear_combination p * hlogsplit
      have hfinal : p * A * Real.log (1 - p)
            + (1 - p) * (((C'.card : ℝ) * (p * Z₀) - M₀) * Real.log (1 - p))
            + p * (((C'.card : ℝ) * (p * Z₁) - M₁) * Real.log (1 - p))
            + p * B * Real.log p + p * (Z₁ * Real.binEntropy p)
          = (((C'.card : ℝ) + 1) * (p * (A + B)) - M) * Real.log (1 - p) := by
        rw [hA, hB, hM, hbinp]
        ring
      have i1 := mul_le_mul_of_nonneg_left hih₀ (show (0 : ℝ) ≤ 1 - p by linarith)
      have i2 := mul_le_mul_of_nonneg_left hih₁ hp₀.le
      have i3 := mul_le_mul_of_nonneg_left hentZ hp₀.le
      linarith [i1, i2, i3, expand, hfinal]

end HypergraphContainers.Sprinkle
