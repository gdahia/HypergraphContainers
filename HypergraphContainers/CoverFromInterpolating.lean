/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Interpolating
public import HypergraphContainers.Sprinkle.Switch
public import HypergraphContainers.Weight
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The cover container lemma from the interpolating one

This file derives Theorem A of Campos and Samotij, *Towards an optimal hypergraph container
lemma*, from their Theorem E, following the derivation in Section 5 of the paper. Let `H` be an
`r`-uniform hypergraph on a finite vertex set `V` and `0 < p ≤ 1 / (8 r²)`. The independent sets
of `H` have fingerprints of at most `8 r² p |V|` vertices, and each container `C` carries a
hypergraph of `p`-weight at most `p |C|` that covers `H[C]` and whose edges have at least two
vertices.

Theorem E is applied with `δ = 1 / (4 r)` and `q = 2 r p`. Its cover `𝓖` of `H[C]` may be replaced
by its minimal edges, and only the edges with at most `r` vertices are needed to cover `H[C]`.
If these had `p`-weight more than `p |C|`, some nonempty independent set `L` and some `s ≤ r`
would have `|∂_L 𝓖^s| p ^ (s - |L|) ≥ 1 / r`; for a largest such `L`, the number `X` of edges of
`∂_L 𝓖^s` inside the random set `W_q` conditioned on being independent in `𝓖` would satisfy
`ℙ(X = 0) ≥ 3 / 4` while `𝔼[X] ≥ 3 μ / 4` and `𝔼[X²] < μ + 7 μ² / 4` for
`μ = |∂_L 𝓖^s| q ^ (s - |L|) ≥ 2`, contradicting the Cauchy–Schwarz inequality
`𝔼[X]² ≤ ℙ(X > 0) 𝔼[X²]`.

## Main results

* `HypergraphContainers.sum_pow_card_le_of_hardcore`: the weight bound for a hypergraph with the
  conclusion of Theorem E.
* `HypergraphContainers.exists_containers_cover_two_le_finset`: Theorem A for finite families of
  finite sets.
* `Hypergraph.exists_containers_cover_two_le`: Theorem A.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

@[expose] public section

open Finset

namespace HypergraphContainers

open Sprinkle

variable {α : Type*} [DecidableEq α] {W K L E T : Finset α} {𝓑 𝓖 : Finset (Finset α)} {r s : ℕ}
  {p q : ℝ}

/-! ### The random subset -/

/-- The `q`-random subset of `W` contains `K ⊆ W` with probability `q ^ |K|`. -/
lemma prob_filter_subset (hKW : K ⊆ W) (q : ℝ) : prob q W {J ∈ W.powerset | K ⊆ J} = q ^ #K := by
  have h := prob_indep_sdiffEdges hKW q (∅ : Finset (Finset α))
  rwa [indep_empty, show sdiffEdges K (∅ : Finset (Finset α)) = ∅ from image_empty _, indep_empty,
    prob_powerset, mul_one] at h

/-- **Harris' inequality** for a decreasing family `𝓑` of subsets of `W` and the increasing
family of the sets containing `K`: `ℙ(K ⊆ W_q ∈ 𝓑) ≤ q ^ |K| ℙ(W_q ∈ 𝓑)`. -/
lemma prob_filter_subset_le (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hKW : K ⊆ W) (h𝓑W : 𝓑 ⊆ W.powerset)
    (h𝓑 : ∀ J ∈ 𝓑, ∀ J' ⊆ J, J' ∈ 𝓑) : prob q W {J ∈ 𝓑 | K ⊆ J} ≤ q ^ #K * prob q W 𝓑 := by
  have h := prob_inter_le_mul (𝓐 := {J ∈ W.powerset | K ⊆ J}) hq₀ hq₁ (filter_subset _ _) h𝓑W
    (fun J hJ J' hJ'W hJJ' ↦ mem_filter.2 ⟨mem_powerset.2 hJ'W, (mem_filter.1 hJ).2.trans hJJ'⟩)
    h𝓑
  rw [prob_filter_subset hKW] at h
  convert h using 2
  ext J
  simp only [mem_filter, mem_inter, mem_powerset]
  exact ⟨fun ⟨hJ, hKJ⟩ ↦ ⟨⟨mem_powerset.1 (h𝓑W hJ), hKJ⟩, hJ⟩, fun ⟨⟨_, hKJ⟩, hJ⟩ ↦ ⟨hJ, hKJ⟩⟩

/-- A proper subset of an edge of an antichain is independent. -/
lemma mem_indep_of_ssubset (h𝓖W : ∀ E ∈ 𝓖, E ⊆ W) (hanti : ∀ E ∈ 𝓖, ∀ F ∈ 𝓖, F ⊆ E → F = E)
    (hE : E ∈ 𝓖) (hKE : K ⊂ E) : K ∈ indep W 𝓖 := by
  refine mem_indep.2 ⟨hKE.subset.trans (h𝓖W E hE), ?_⟩
  intro F hF hFK
  rw [hanti E hE F hF (hFK.trans hKE.subset)] at hFK
  exact hKE.not_subset hFK

/-- **The Cauchy–Schwarz inequality** `𝔼[X]² ≤ ℙ(X > 0) 𝔼[X²]` for the number `X` of the sets
`k i`, `i ∈ 𝓚`, contained in the random subset of `W` restricted to `𝓘`. -/
lemma sq_sum_prob_le {ι : Type*} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (𝓘 : Finset (Finset α))
    (𝓚 : Finset ι) (k : ι → Finset α) :
    (∑ i ∈ 𝓚, prob q W {J ∈ 𝓘 | k i ⊆ J}) ^ 2 ≤
      prob q W {J ∈ 𝓘 | ∃ i ∈ 𝓚, k i ⊆ J} *
        ∑ i ∈ 𝓚, ∑ j ∈ 𝓚, prob q W {J ∈ 𝓘 | k i ∪ k j ⊆ J} := by
  classical
  set X : Finset α → ℝ := fun J ↦ #{i ∈ 𝓚 | k i ⊆ J}
  have h₁ : ∑ i ∈ 𝓚, prob q W {J ∈ 𝓘 | k i ⊆ J} =
      ∑ J ∈ 𝓘 with ∃ i ∈ 𝓚, k i ⊆ J, wgt q W J * X J := by
    rw [sum_filter_of_ne]
    · simp only [prob_eq_sum_wgt, sum_filter, X, natCast_card_filter, mul_sum, mul_ite, mul_one,
        mul_zero]
      exact sum_comm
    · intro J _ hJ
      obtain ⟨i, hi⟩ := card_ne_zero.1 (Nat.cast_ne_zero.1 (right_ne_zero_of_mul hJ))
      exact ⟨i, (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩
  have h₂ : ∑ i ∈ 𝓚, ∑ j ∈ 𝓚, prob q W {J ∈ 𝓘 | k i ∪ k j ⊆ J} =
      ∑ J ∈ 𝓘, wgt q W J * X J ^ 2 := by
    have h (J : Finset α) : wgt q W J * X J ^ 2 =
        ∑ i ∈ 𝓚, ∑ j ∈ 𝓚, if k i ∪ k j ⊆ J then wgt q W J else 0 := by
      simp only [X, natCast_card_filter, sq, mul_sum, union_subset_iff, mul_ite,
        mul_one, mul_zero, ite_and]
      refine sum_congr rfl ?_
      intro i _
      split_ifs <;> simp
    rw [sum_congr rfl fun J _ ↦ h J]
    symm
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_comm]
    simp only [prob_eq_sum_wgt, sum_filter]
  rw [h₁, h₂, prob_eq_sum_wgt]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (r := fun J ↦ wgt q W J * X J)
    (f := fun J ↦ wgt q W J) (g := fun J ↦ wgt q W J * X J ^ 2)
    (fun J _ ↦ wgt_nonneg hq₀ hq₁ W J) (fun J _ ↦ mul_nonneg (wgt_nonneg hq₀ hq₁ W J) (sq_nonneg _))
    fun J _ ↦ le_of_eq (by ring)).trans ?_
  gcongr
  · exact sum_nonneg fun J _ ↦ wgt_nonneg hq₀ hq₁ W J
  · exact fun J _ _ ↦ mul_nonneg (wgt_nonneg hq₀ hq₁ W J) (sq_nonneg _)
  · exact filter_subset _ _

/-- If `L ⊆ E` for every `E ∈ 𝓚 ⊆ 𝓖`, then
`ℙ(L ⊆ W_q ∈ ℐ(𝓖)) ≤ q ^ |L| ℙ(W_q ∈ ℐ(𝓖) and no E \ L ⊆ W_q)`. -/
lemma prob_filter_subset_le_pow_mul (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hLW : L ⊆ W)
    (𝓚 : Finset (Finset α)) (h𝓚 : ∀ E ∈ 𝓚, E ∈ 𝓖 ∧ L ⊆ E) :
    prob q W {J ∈ indep W 𝓖 | L ⊆ J} ≤
      q ^ #L * prob q W {J ∈ indep W 𝓖 | ∀ E ∈ 𝓚, ¬ E \ L ⊆ J} := by
  refine (prob_mono hq₀ hq₁ ?_).trans
    (prob_filter_subset_le hq₀ hq₁ hLW ((filter_subset _ _).trans indep_subset_powerset) ?_)
  · intro J hJ
    obtain ⟨hJ, hLJ⟩ := mem_filter.1 hJ
    refine mem_filter.2 ⟨mem_filter.2 ⟨hJ, ?_⟩, hLJ⟩
    intro E hE hEJ
    exact (mem_indep.1 hJ).2 E (h𝓚 E hE).1
      ((sdiff_subset_union_right.1 hEJ).trans (union_subset le_rfl hLJ))
  · intro J hJ J' hJ'J
    obtain ⟨hJ, h⟩ := mem_filter.1 hJ
    exact mem_filter.2 ⟨indep_mono_subset hJ hJ'J, fun E hE hEJ' ↦ h E hE (hEJ'.trans hJ'J)⟩

/-! ### Numerical bounds -/

lemma three_div_four_le_pow {k : ℕ} (hk : k < r) : 3 / 4 ≤ (1 - 1 / (4 * r : ℝ)) ^ k := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt hk
  have hkr : (k : ℝ) ≤ r := by exact_mod_cast hk.le
  have h := one_add_mul_le_pow (a := -(1 / (4 * r : ℝ))) (by
    have : 1 / (4 * r : ℝ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith) k
  have : k * (1 / (4 * r : ℝ)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [← sub_eq_add_neg] at h
  linarith

lemma one_add_pow_lt {k : ℕ} (hk : k < r) : (1 + 1 / (2 * r : ℝ)) ^ k < 7 / 4 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hkr : (k : ℝ) ≤ r := by exact_mod_cast hk.le
  have hexp : Real.exp (1 / 2) < 7 / 4 := by
    have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  refine lt_of_le_of_lt ?_ hexp
  calc (1 + 1 / (2 * r : ℝ)) ^ k ≤ Real.exp (1 / (2 * r)) ^ k := by
        gcongr
        linarith [Real.add_one_le_exp (1 / (2 * r : ℝ))]
    _ = Real.exp (k * (1 / (2 * r))) := (Real.exp_nat_mul _ k).symm
    _ ≤ Real.exp (1 / 2) := by
        rw [Real.exp_le_exp, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

/-! ### Double counting -/

/-- If no vertex `v` and no `s ∈ [2, r]` has `r |∂_v 𝓖^s| p ^ (s - 1) ≥ 1`, then the edges of `𝓖`
with at most `r` vertices have `p`-weight at most `p |W|`. -/
lemma sum_pow_card_le_of_forall_lt (h𝓖W : ∀ E ∈ 𝓖, E ⊆ W) (h𝓖 : ∀ E ∈ 𝓖, 2 ≤ #E) (hr : 0 < r)
    (hp : 0 ≤ p) (h : ∀ v ∈ W, ∀ s ∈ Icc 2 r, r * #{E ∈ unif s 𝓖 | {v} ⊆ E} * p ^ (s - 1) < 1) :
    ∑ E ∈ 𝓖 with #E ≤ r, p ^ #E ≤ p * #W := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  calc ∑ E ∈ 𝓖 with #E ≤ r, p ^ #E ≤ ∑ E ∈ 𝓖 with #E ≤ r, ∑ v ∈ W with v ∈ E, p ^ #E := by
        apply sum_le_sum
        intro E hE
        obtain ⟨hE, -⟩ := mem_filter.1 hE
        rw [sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_eq_right.2 (h𝓖W E hE)]
        have : (1 : ℝ) ≤ #E := by exact_mod_cast (h𝓖 E hE).trans' one_le_two
        nlinarith [pow_nonneg hp #E]
    _ = ∑ v ∈ W, ∑ E ∈ 𝓖 with #E ≤ r ∧ v ∈ E, p ^ #E :=
        sum_comm' fun E v ↦ by simp only [mem_filter]; tauto
    _ = ∑ v ∈ W, ∑ s ∈ Icc 2 r, #{E ∈ unif s 𝓖 | {v} ⊆ E} * p ^ s := by
        refine sum_congr rfl ?_
        intro v _
        rw [← sum_fiberwise_of_maps_to (g := card) (t := Icc 2 r) fun E hE ↦ by
          obtain ⟨hE, hEr, -⟩ := mem_filter.1 hE
          exact mem_Icc.2 ⟨h𝓖 E hE, hEr⟩]
        refine sum_congr rfl ?_
        intro s hs
        rw [sum_congr rfl fun E hE ↦ by rw [(mem_filter.1 hE).2], sum_const, nsmul_eq_mul]
        congr 3
        ext E
        simp only [mem_filter, mem_unif, singleton_subset_iff]
        constructor
        · rintro ⟨⟨hE, -, hvE⟩, hEs⟩
          exact ⟨⟨hE, hEs⟩, hvE⟩
        · rintro ⟨⟨hE, hEs⟩, hvE⟩
          exact ⟨⟨hE, hEs ▸ (mem_Icc.1 hs).2, hvE⟩, hEs⟩
    _ ≤ ∑ v ∈ W, ∑ s ∈ Icc 2 r, p / r := by
        apply sum_le_sum
        intro v hv
        apply sum_le_sum
        intro s hs
        have h₁ := h v hv s hs
        rw [show p ^ s = p ^ (s - 1) * p by
          rw [← pow_succ, Nat.sub_add_cancel ((mem_Icc.1 hs).1.trans' one_le_two)],
          le_div_iff₀ hr']
        nlinarith
    _ ≤ p * #W := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Icc, mul_comm p]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have : ((r + 1 - 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega)
        rw [mul_div_assoc', div_le_iff₀ hr']
        nlinarith

/-! ### The second moment -/

/-- Let `L` be a largest independent set with `r |∂_L 𝓖^s| p ^ (s - |L|) ≥ 1`, let `E ∈ 𝓖^s`
contain `L` and let `T ⊆ E \ L`. With `q = 2 r p`, the number of edges of `𝓖^s` containing `L ∪ T`
times `q ^ (s - |L| - |T|)` is at most `μ (1 / (2 r)) ^ |T|`, plus `1` when `T = E \ L`, where
`μ = |∂_L 𝓖^s| q ^ (s - |L|)`. -/
lemma card_filter_mul_pow_le (h𝓖W : ∀ E ∈ 𝓖, E ⊆ W)
    (hanti : ∀ E ∈ 𝓖, ∀ F ∈ 𝓖, F ⊆ E → F = E) (hr : 0 < r) (hp₀ : 0 < p)
    (hheavy : 1 ≤ r * #{E ∈ unif s 𝓖 | L ⊆ E} * p ^ (s - #L))
    (hmax : ∀ L' ∈ indep W 𝓖, #L < #L' → r * #{E ∈ unif s 𝓖 | L' ⊆ E} * p ^ (s - #L') < 1)
    (hE : E ∈ unif s 𝓖) (hLE : L ⊆ E) (hT : T ⊆ E \ L) :
    #{E' ∈ unif s 𝓖 | L ⊆ E' ∧ T ⊆ E'} * (2 * r * p) ^ (s - #L - #T) ≤
      #{E' ∈ unif s 𝓖 | L ⊆ E'} * (2 * r * p) ^ (s - #L) * (1 / (2 * r)) ^ #T +
        if T = E \ L then 1 else 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨hE𝓖, hEs⟩ := mem_unif.1 hE
  have hEL : #(E \ L) = s - #L := by rw [card_sdiff_of_subset hLE, hEs]
  have hTm : #T ≤ s - #L := hEL ▸ card_le_card hT
  by_cases hTK : T = E \ L
  · have hle : #{E' ∈ unif s 𝓖 | L ⊆ E' ∧ T ⊆ E'} ≤ 1 := by
      refine card_le_one.2 ?_
      intro E₁ h₁ E₂ h₂
      have key (E' : Finset α) (h : E' ∈ {E' ∈ unif s 𝓖 | L ⊆ E' ∧ T ⊆ E'}) : E = E' := by
        obtain ⟨hE'u, hLE', hTE'⟩ := mem_filter.1 h
        refine eq_of_subset_of_card_le ?_ (by rw [hEs, (mem_unif.1 hE'u).2])
        rw [← sdiff_union_of_subset hLE, ← hTK]
        exact union_subset hTE' hLE'
      rw [← key E₁ h₁, ← key E₂ h₂]
    rw [ite_eq_left hTK, show s - #L - #T = 0 by rw [hTK, hEL, Nat.sub_self], pow_zero, mul_one]
    have : (#{E' ∈ unif s 𝓖 | L ⊆ E' ∧ T ⊆ E'} : ℝ) ≤ 1 := by exact_mod_cast hle
    have : (0 : ℝ) ≤ #{E' ∈ unif s 𝓖 | L ⊆ E'} * (2 * r * p) ^ (s - #L) * (1 / (2 * r)) ^ #T := by
      positivity
    linarith
  rw [ite_eq_right hTK, add_zero]
  by_cases hT₀ : T = ∅
  · subst hT₀
    simp
  by_cases hc : #{E' ∈ unif s 𝓖 | L ⊆ E' ∧ T ⊆ E'} = 0
  · rw [hc, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨E', hE'⟩ := card_pos.1 (Nat.pos_of_ne_zero hc)
  obtain ⟨hE'u, hLE', hTE'⟩ := mem_filter.1 hE'
  have hdisj : Disjoint L T := disjoint_sdiff.mono_right hT
  have hLT : #(L ∪ T) = #L + #T := card_union_of_disjoint hdisj
  have hTlt : #T < s - #L :=
    lt_of_le_of_ne hTm fun h ↦ hTK (eq_of_subset_of_card_le hT (by rw [hEL, h]))
  have hLs : #L ≤ s := hEs ▸ card_le_card hLE
  have hind : L ∪ T ∈ indep W 𝓖 := by
    refine mem_indep_of_ssubset h𝓖W hanti (mem_unif.1 hE'u).1
      (Finset.ssubset_iff_subset_ne.2 ⟨union_subset hLE' hTE', ?_⟩)
    intro h
    have := congrArg card h
    rw [hLT, (mem_unif.1 hE'u).2] at this
    omega
  have hlt := hmax (L ∪ T) hind (by
    rw [hLT]
    have := card_pos.2 (nonempty_iff_ne_empty.2 hT₀)
    omega)
  rw [hLT, show s - (#L + #T) = s - #L - #T by omega,
    show {E'' ∈ unif s 𝓖 | L ∪ T ⊆ E''} = {E' ∈ unif s 𝓖 | L ⊆ E' ∧ T ⊆ E'} by
      simp only [union_subset_iff]] at hlt
  set c : ℝ := ((#{E' ∈ unif s 𝓖 | L ⊆ E' ∧ T ⊆ E'} : ℕ) : ℝ)
  set N : ℝ := ((#{E' ∈ unif s 𝓖 | L ⊆ E'} : ℕ) : ℝ)
  have hkey : c * p ^ (s - #L - #T) ≤ N * p ^ (s - #L) := by
    refine (lt_of_mul_lt_mul_left ?_ hr'.le).le
    linarith
  have hpow : (2 * r * p) ^ (s - #L) * (1 / (2 * r)) ^ #T =
      (2 * r) ^ (s - #L - #T) * p ^ (s - #L) := by
    rw [mul_pow, ← Nat.sub_add_cancel hTm, pow_add, Nat.add_sub_cancel]
    field_simp
    rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow]
  calc c * (2 * r * p) ^ (s - #L - #T) = (2 * r) ^ (s - #L - #T) * (c * p ^ (s - #L - #T)) := by
        rw [mul_pow]; ring
    _ ≤ (2 * r) ^ (s - #L - #T) * (N * p ^ (s - #L)) := by gcongr
    _ = N * (2 * r * p) ^ (s - #L) * (1 / (2 * r)) ^ #T := by rw [mul_assoc N, hpow]; ring

/-- The second moment bound: for an edge `E ∈ 𝓖^s` containing a largest heavy set `L`, with
`q = 2 r p`, `m = s - |L|` and `μ = |∂_L 𝓖^s| q ^ m`,
`∑_{E' ∈ 𝓖^s, L ⊆ E'} q ^ |(E \ L) ∪ (E' \ L)| ≤ q ^ m (1 + μ (1 + 1 / (2 r)) ^ m)`. -/
lemma sum_pow_card_union_le (h𝓖W : ∀ E ∈ 𝓖, E ⊆ W)
    (hanti : ∀ E ∈ 𝓖, ∀ F ∈ 𝓖, F ⊆ E → F = E) (hr : 0 < r) (hp₀ : 0 < p)
    (hheavy : 1 ≤ r * #{E ∈ unif s 𝓖 | L ⊆ E} * p ^ (s - #L))
    (hmax : ∀ L' ∈ indep W 𝓖, #L < #L' → r * #{E ∈ unif s 𝓖 | L' ⊆ E} * p ^ (s - #L') < 1)
    (hE : E ∈ unif s 𝓖) (hLE : L ⊆ E) :
    ∑ E' ∈ unif s 𝓖 with L ⊆ E', (2 * r * p) ^ #(E \ L ∪ E' \ L) ≤
      (2 * r * p) ^ (s - #L) * (1 + #{E' ∈ unif s 𝓖 | L ⊆ E'} * (2 * r * p) ^ (s - #L) *
        (1 + 1 / (2 * r)) ^ (s - #L)) := by
  set q := 2 * r * p
  set m := s - #L
  set K := E \ L
  have hK : #K = m := by rw [card_sdiff_of_subset hLE, (mem_unif.1 hE).2]
  have hcard (E' : Finset α) (hE' : E' ∈ {E' ∈ unif s 𝓖 | L ⊆ E'}) :
      #(K ∪ E' \ L) = m + (m - #(K ∩ (E' \ L))) := by
    obtain ⟨hE'u, hLE'⟩ := mem_filter.1 hE'
    have hK' : #(E' \ L) = m := by rw [card_sdiff_of_subset hLE', (mem_unif.1 hE'u).2]
    have h := card_union_add_card_inter K (E' \ L)
    have h' := card_le_card (inter_subset_left : K ∩ (E' \ L) ⊆ K)
    omega
  calc ∑ E' ∈ unif s 𝓖 with L ⊆ E', q ^ #(K ∪ E' \ L)
      = q ^ m * ∑ E' ∈ unif s 𝓖 with L ⊆ E', q ^ (m - #(K ∩ (E' \ L))) := by
        rw [mul_sum]
        exact sum_congr rfl fun E' hE' ↦ by rw [hcard E' hE', pow_add]
    _ ≤ q ^ m * ∑ T ∈ K.powerset, #{E' ∈ unif s 𝓖 | L ⊆ E' ∧ T ⊆ E'} * q ^ (m - #T) := by
        gcongr
        calc ∑ E' ∈ unif s 𝓖 with L ⊆ E', q ^ (m - #(K ∩ (E' \ L)))
            ≤ ∑ E' ∈ unif s 𝓖 with L ⊆ E', ∑ T ∈ K.powerset with T ⊆ E', q ^ (m - #T) := by
              refine sum_le_sum fun E' _ ↦ single_le_sum (f := fun T ↦ q ^ (m - #T))
                (fun _ _ ↦ by positivity) (mem_filter.2 ⟨mem_powerset.2 inter_subset_left,
                  inter_subset_right.trans sdiff_subset⟩)
          _ = ∑ T ∈ K.powerset, ∑ E' ∈ unif s 𝓖 with L ⊆ E' ∧ T ⊆ E', q ^ (m - #T) :=
              sum_comm' fun E' T ↦ by simp only [mem_filter]; tauto
          _ = _ := sum_congr rfl fun T _ ↦ by rw [sum_const, nsmul_eq_mul]
    _ ≤ q ^ m * ∑ T ∈ K.powerset, (#{E' ∈ unif s 𝓖 | L ⊆ E'} * q ^ m * (1 / (2 * r)) ^ #T +
          if T = K then 1 else 0) := by
        gcongr with T hT
        exact card_filter_mul_pow_le h𝓖W hanti hr hp₀ hheavy hmax hE hLE (mem_powerset.1 hT)
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_powerset_self K)]
        have h := sum_pow_mul_eq_add_pow (1 / (2 * r : ℝ)) 1 K
        simp only [one_pow, mul_one] at h
        rw [h, hK]
        ring

/-! ### The weight of the cover -/

/-- The heart of the derivation. Suppose that `𝓖` is an antichain on `W` whose edges have at least
two vertices, and that `ℙ(K ⊆ W_q | W_q ∈ ℐ(𝓖)) ≥ ((1 - δ) q) ^ |K|` for every independent `K`,
where `δ = 1 / (4 r)` and `q = 2 r p ≤ δ`. If a nonempty independent set `L` and `s ≤ r` are such
that every larger independent set `L'` has `r |∂_{L'} 𝓖^s| p ^ (s - |L'|) < 1`, then so does `L`. -/
lemma lt_one_of_forall_lt (h𝓖W : ∀ E ∈ 𝓖, E ⊆ W)
    (hanti : ∀ E ∈ 𝓖, ∀ F ∈ 𝓖, F ⊆ E → F = E) (h𝓖 : ∀ E ∈ 𝓖, 2 ≤ #E) (hr : 0 < r)
    (hp₀ : 0 < p) (hp : 8 * r ^ 2 * p ≤ 1)
    (hhard : ∀ K ∈ indep W 𝓖, (1 - 1 / (4 * r)) ^ #K * (2 * r * p) ^ #K *
      prob (2 * r * p) W (indep W 𝓖) ≤ prob (2 * r * p) W {J ∈ indep W 𝓖 | K ⊆ J})
    (hL : L ∈ indep W 𝓖) (hLne : L.Nonempty) (hsr : s ≤ r)
    (hmax : ∀ L' ∈ indep W 𝓖, #L < #L' → r * #{E ∈ unif s 𝓖 | L' ⊆ E} * p ^ (s - #L') < 1) :
    r * #{E ∈ unif s 𝓖 | L ⊆ E} * p ^ (s - #L) < 1 := by
  by_contra hheavy
  push Not at hheavy
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq₀ : 0 < 2 * r * p := by positivity
  have hq₁ : 2 * r * p < 1 := by nlinarith
  have h𝓚 : ∀ E ∈ {E ∈ unif s 𝓖 | L ⊆ E}, E ∈ 𝓖 ∧ L ⊆ E := fun E hE ↦
    ⟨(mem_unif.1 (mem_filter.1 hE).1).1, (mem_filter.1 hE).2⟩
  obtain ⟨E, hE⟩ : ({E ∈ unif s 𝓖 | L ⊆ E} : Finset (Finset α)).Nonempty := by
    refine card_pos.1 (Nat.pos_of_ne_zero ?_)
    intro h
    rw [h, Nat.cast_zero, mul_zero, zero_mul] at hheavy
    linarith
  obtain ⟨hEu, hLE⟩ := mem_filter.1 hE
  have hLs : #L < s := by
    refine (mem_unif.1 hEu).2 ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hLE, ?_⟩)
    intro h
    exact (mem_indep.1 hL).2 E (h𝓚 E hE).1 (h ▸ subset_rfl)
  have hmr : s - #L < r := by have := card_pos.2 hLne; omega
  set q := 2 * r * p with hq
  set 𝓚 := ({E ∈ unif s 𝓖 | L ⊆ E} : Finset (Finset α)) with h𝓚def
  set Z := prob q W (indep W 𝓖) with hZ
  set μ := (#𝓚 : ℝ) * q ^ (s - #L) with hμ
  set c := (1 + 1 / (2 * r : ℝ)) ^ (s - #L) with hc
  have hZ₀ : 0 < Z := prob_pos hq₀ hq₁ (indep_nonempty fun h ↦ by simpa using h𝓖 ∅ h)
  have hμ₂ : 2 ≤ μ := by
    have h₁ : (2 * r : ℝ) ≤ (2 * r) ^ (s - #L) := le_self_pow₀ (by linarith) (by omega)
    have h₂ : 2 * r ≤ μ * r := by
      rw [hμ, hq, mul_pow]
      nlinarith [pow_pos hp₀ (s - #L), pow_pos (by positivity : (0 : ℝ) < 2 * r) (s - #L)]
    exact le_of_mul_le_mul_right h₂ (by linarith)
  have hB : 3 / 4 * Z ≤ prob q W {J ∈ indep W 𝓖 | ∀ E ∈ 𝓚, ¬ E \ L ⊆ J} := by
    have h₁ := (hhard L hL).trans
      (prob_filter_subset_le_pow_mul hq₀.le hq₁.le (mem_indep.1 hL).1 𝓚 h𝓚)
    rw [mul_comm ((1 - 1 / (4 * r : ℝ)) ^ #L), mul_assoc] at h₁
    have h₂ := le_of_mul_le_mul_left h₁ (pow_pos hq₀ #L)
    nlinarith [three_div_four_le_pow (r := r) (by omega : #L < r)]
  have hP : prob q W {J ∈ indep W 𝓖 | ∃ E ∈ 𝓚, E \ L ⊆ J} ≤ Z / 4 := by
    have h := sum_filter_add_sum_filter_not (indep W 𝓖) (fun J ↦ ∃ E ∈ 𝓚, E \ L ⊆ J) (wgt q W)
    simp only [not_exists, not_and] at h
    rw [← prob_eq_sum_wgt, ← prob_eq_sum_wgt, ← prob_eq_sum_wgt] at h
    linarith
  have hM₁ : 3 / 4 * μ * Z ≤ ∑ E ∈ 𝓚, prob q W {J ∈ indep W 𝓖 | E \ L ⊆ J} := by
    calc 3 / 4 * μ * Z ≤ #𝓚 * ((1 - 1 / (4 * r)) ^ (s - #L) * q ^ (s - #L) * Z) := by
          rw [hμ]
          have := three_div_four_le_pow (r := r) hmr
          have : 0 ≤ (#𝓚 : ℝ) * q ^ (s - #L) * Z := by positivity
          nlinarith
      _ = ∑ E ∈ 𝓚, (1 - 1 / (4 * r)) ^ (s - #L) * q ^ (s - #L) * Z := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun E hE ↦ by
          obtain ⟨hE𝓖, hLE⟩ := h𝓚 E hE
          have h := hhard (E \ L) (mem_indep_of_ssubset h𝓖W hanti hE𝓖 (sdiff_ssubset hLE hLne))
          rwa [card_sdiff_of_subset hLE, (mem_unif.1 (mem_filter.1 hE).1).2] at h
  have hM₂ : ∑ E ∈ 𝓚, ∑ E' ∈ 𝓚, prob q W {J ∈ indep W 𝓖 | E \ L ∪ E' \ L ⊆ J} ≤
      μ * (1 + μ * c) * Z := by
    calc ∑ E ∈ 𝓚, ∑ E' ∈ 𝓚, prob q W {J ∈ indep W 𝓖 | E \ L ∪ E' \ L ⊆ J}
        ≤ ∑ E ∈ 𝓚, ∑ E' ∈ 𝓚, q ^ #(E \ L ∪ E' \ L) * Z := by
          apply sum_le_sum
          intro E hE
          apply sum_le_sum
          intro E' hE'
          refine prob_filter_subset_le hq₀.le hq₁.le (union_subset ?_ ?_) indep_subset_powerset
            fun J hJ J' hJ'J ↦ indep_mono_subset hJ hJ'J
          · exact sdiff_subset.trans (h𝓖W E (h𝓚 E hE).1)
          · exact sdiff_subset.trans (h𝓖W E' (h𝓚 E' hE').1)
      _ = Z * ∑ E ∈ 𝓚, ∑ E' ∈ 𝓚, q ^ #(E \ L ∪ E' \ L) := by
          rw [mul_comm Z, sum_mul]
          simp only [sum_mul]
      _ ≤ Z * ∑ E ∈ 𝓚, q ^ (s - #L) * (1 + μ * c) := by
          gcongr with E hE
          exact sum_pow_card_union_le h𝓖W hanti hr hp₀ hheavy hmax (mem_filter.1 hE).1
            (mem_filter.1 hE).2
      _ = μ * (1 + μ * c) * Z := by
          rw [sum_const, nsmul_eq_mul, hμ]
          ring
  have hCS := sq_sum_prob_le hq₀.le hq₁.le (W := W) (indep W 𝓖) 𝓚 (· \ L)
  have h₁ : (3 / 4 * μ * Z) ^ 2 ≤ Z / 4 * (μ * (1 + μ * c) * Z) :=
    (pow_le_pow_left₀ (by positivity) hM₁ 2).trans (hCS.trans (mul_le_mul hP hM₂
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ prob_nonneg hq₀.le hq₁.le _ _) (by positivity)))
  have h₂ : 9 * μ ≤ 4 * (1 + μ * c) := by
    refine le_of_mul_le_mul_right (a := μ * Z ^ 2 / 16) ?_ (by positivity)
    calc 9 * μ * (μ * Z ^ 2 / 16) = (3 / 4 * μ * Z) ^ 2 := by ring
      _ ≤ Z / 4 * (μ * (1 + μ * c) * Z) := h₁
      _ = 4 * (1 + μ * c) * (μ * Z ^ 2 / 16) := by ring
  nlinarith [mul_lt_mul_of_pos_left (one_add_pow_lt hmr) (by linarith : 0 < μ)]

/-- **The weight bound.** Let `𝓖` be an antichain on `W` whose edges have at least two vertices,
and suppose that `ℙ(K ⊆ W_q | W_q ∈ ℐ(𝓖)) ≥ ((1 - δ) q) ^ |K|` for every independent `K`, where
`δ = 1 / (4 r)` and `q = 2 r p ≤ δ`. Then the edges of `𝓖` with at most `r` vertices have `p`-weight
at most `p |W|`. -/
lemma sum_pow_card_le_of_hardcore (h𝓖W : ∀ E ∈ 𝓖, E ⊆ W)
    (hanti : ∀ E ∈ 𝓖, ∀ F ∈ 𝓖, F ⊆ E → F = E) (h𝓖 : ∀ E ∈ 𝓖, 2 ≤ #E) (hr : 0 < r)
    (hp₀ : 0 < p) (hp : 8 * r ^ 2 * p ≤ 1)
    (hhard : ∀ K ∈ indep W 𝓖, (1 - 1 / (4 * r)) ^ #K * (2 * r * p) ^ #K *
      prob (2 * r * p) W (indep W 𝓖) ≤ prob (2 * r * p) W {J ∈ indep W 𝓖 | K ⊆ J}) :
    ∑ E ∈ 𝓖 with #E ≤ r, p ^ #E ≤ p * #W := by
  refine sum_pow_card_le_of_forall_lt h𝓖W h𝓖 hr hp₀.le ?_
  intro v hv s hs
  by_contra hheavy
  push Not at hheavy
  set 𝓛 := {L ∈ indep W 𝓖 | L.Nonempty ∧ 1 ≤ r * #{E ∈ unif s 𝓖 | L ⊆ E} * p ^ (s - #L)}
  have hv𝓛 : {v} ∈ 𝓛 := by
    refine mem_filter.2 ⟨mem_indep.2 ⟨singleton_subset_iff.2 hv, ?_⟩, singleton_nonempty v,
      by simpa using hheavy⟩
    intro E hE hEv
    have := (h𝓖 E hE).trans (card_le_card hEv)
    simp at this
  obtain ⟨L, hL𝓛, hLmax⟩ := exists_max_image 𝓛 card ⟨{v}, hv𝓛⟩
  obtain ⟨hL, hLne, hLheavy⟩ := mem_filter.1 hL𝓛
  refine (lt_one_of_forall_lt h𝓖W hanti h𝓖 hr hp₀ hp hhard hL hLne (mem_Icc.1 hs).2
    ?_).not_ge hLheavy
  intro L' hL' hLL'
  by_contra h
  have := hLmax L' (mem_filter.2 ⟨hL', card_pos.1 (by omega), not_lt.1 h⟩)
  omega

/-! ### The cover container lemma -/

omit [DecidableEq α] in
/-- **The cover container lemma** (Theorem A) for finite families of finite sets. Let `𝓗₀` be an
`r`-uniform family of subsets of a finite set `V` and `0 < p ≤ 1 / (8 r²)`. There are fingerprints
`𝒮` and maps `g` and `f` such that `g I ⊆ I ⊆ f (g I)` for every independent set `I`, every
fingerprint has at most `8 r² p |V|` elements, and for every fingerprint `S` the members of `𝓗₀`
inside `f S` are covered by a family of subsets of `f S` of `p`-weight at most `p |f S|` whose
members have at least two elements. -/
theorem exists_containers_cover_two_le_finset {V : Finset α} {𝓗₀ : Finset (Finset α)}
    (hsub : ∀ E ∈ 𝓗₀, E ⊆ V) (hunif : ∀ E ∈ 𝓗₀, #E = r) (hp₀ : 0 < p)
    (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ (𝒮 : Finset (Finset α)) (g f : Finset α → Finset α),
      (∀ I ⊆ V, (∀ E ∈ 𝓗₀, ¬ E ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V ∧ f S ⊆ V ∧ #S ≤ 8 * r ^ 2 * p * #V ∧
        ∃ 𝓖 : Finset (Finset α), (∀ E ∈ 𝓖, E ⊆ f S) ∧ (∀ E ∈ 𝓖, 2 ≤ #E) ∧
          (∀ F ∈ 𝓗₀, F ⊆ f S → ∃ E ∈ 𝓖, E ⊆ F) ∧ ∑ E ∈ 𝓖, p ^ #E ≤ p * #(f S) := by
  classical
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · norm_num at hp
    linarith
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp' : 8 * r ^ 2 * p ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hp
  obtain ⟨𝒮, g, f, hmain, hfing⟩ := exists_containers_interpolating_finset (p := 2 * r * p)
    (δ := 1 / (4 * r)) hsub (by positivity)
    (by rw [le_div_iff₀ (by positivity)]; nlinarith) (by rw [div_lt_one (by positivity)]; linarith)
  refine ⟨𝒮, g, f, hmain, ?_⟩
  intro S hS
  obtain ⟨hSV, hfV, hcard, 𝓖, h𝓖sub, h𝓖two, h𝓖cov, h𝓖hard⟩ := hfing S hS
  refine ⟨hSV, hfV, ?_, {E ∈ minl 𝓖 | #E ≤ r},
    fun E hE ↦ (h𝓖sub E (minl_subset (mem_filter.1 hE).1)).trans sdiff_subset,
    fun E hE ↦ h𝓖two E (minl_subset (mem_filter.1 hE).1), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hcard
    linarith
  · intro F hF hFS
    obtain ⟨E, hE, hEF⟩ := h𝓖cov F hF hFS
    obtain ⟨E', hE', hE'E⟩ := exists_mem_minl_subset hE
    exact ⟨E', mem_filter.2 ⟨hE', (card_le_card (hE'E.trans hEF)).trans (hunif F hF).le⟩,
      hE'E.trans hEF⟩
  refine (sum_pow_card_le_of_hardcore (fun E hE ↦ h𝓖sub E (minl_subset hE)) ?_
    (fun E hE ↦ h𝓖two E (minl_subset hE)) hr hp₀ hp' ?_).trans ?_
  · intro E hE F hF hFE
    by_contra hne
    exact (mem_minl.1 hE).2 F (minl_subset hF) (Finset.ssubset_iff_subset_ne.2 ⟨hFE, hne⟩)
  · simpa only [indep_minl] using h𝓖hard
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sdiff_subset) hp₀.le

end HypergraphContainers

open HypergraphContainers

namespace Hypergraph

private theorem exists_containers_cover_two_le_raw {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : H.IsUniform r) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ S.ncard ≤ 8 * r ^ 2 * p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ G.weight p ≤ p * (f S).ncard := by
  classical
  set V : Finset α := hV.toFinset with hVdef
  have hVcoe : (V : Set α) = V(H) := hV.coe_toFinset
  set toF : Set α → Finset α := fun s ↦ {v ∈ V | v ∈ s} with htoFdef
  have htoF : ∀ s ⊆ V(H), ((toF s : Finset α) : Set α) = s := by
    intro s hs
    ext x
    simp only [htoFdef, Finset.coe_filter, Set.mem_ofPred_eq, ← Finset.mem_coe, hVcoe]
    exact ⟨And.right, fun hx ↦ ⟨hs hx, hx⟩⟩
  have htoFfin : ∀ K : Finset α, K ⊆ V → toF (K : Set α) = K := by
    intro K hK
    ext x
    simp only [htoFdef, Finset.mem_filter, Finset.mem_coe]
    exact ⟨And.right, fun hx ↦ ⟨hK hx, hx⟩⟩
  set 𝓗₀ : Finset (Finset α) := {E ∈ V.powerset | (E : Set α) ∈ E(H)} with h𝓗₀def
  have hmem𝓗₀ : ∀ E : Finset α, E ∈ 𝓗₀ ↔ (E : Set α) ∈ E(H) := by
    intro E
    rw [h𝓗₀def, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨And.right, ?_⟩
    intro hE
    refine ⟨?_, hE⟩
    intro x hx
    rw [← Finset.mem_coe, hVcoe]
    exact Hypergraph.subset_vertexSet_of_mem_edgeSet hE hx
  obtain ⟨𝒮f, gf, ff, hmain, hfing⟩ := exists_containers_cover_two_le_finset (V := V) (𝓗₀ := 𝓗₀)
    (fun E hE ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1)
    (fun E hE ↦ by rw [← Set.ncard_coe_finset]; exact hH _ ((hmem𝓗₀ E).1 hE)) hp₀ hp
  have hindep : ∀ I ∈ H.indepSets, toF I ⊆ V ∧ ∀ E ∈ 𝓗₀, ¬ E ⊆ toF I := by
    intro I hI
    refine ⟨Finset.filter_subset .., ?_⟩
    intro E hE hEI
    refine hI.2 _ ((hmem𝓗₀ E).1 hE) ?_
    rw [← htoF I hI.1]
    exact_mod_cast hEI
  refine ⟨(fun S : Finset α ↦ (S : Set α)) '' (𝒮f : Set (Finset α)),
    fun I ↦ ((gf (toF I) : Finset α) : Set α), fun S ↦ ((ff (toF S) : Finset α) : Set α), ?_, ?_⟩
  · intro I hI
    dsimp only
    obtain ⟨hmem, hsub, hsup⟩ := hmain (toF I) (hindep I hI).1 (hindep I hI).2
    refine ⟨⟨gf (toF I), hmem, rfl⟩, (Finset.coe_subset.2 hsub).trans (htoF I hI.1).subset, ?_⟩
    rw [htoFfin _ (hfing _ hmem).1]
    exact (htoF I hI.1).symm.subset.trans (Finset.coe_subset.2 hsup)
  · rintro S ⟨Sf, hSf, rfl⟩
    dsimp only
    obtain ⟨hSV, hfV, hcard, 𝓖, h𝓖sub, h𝓖two, h𝓖cov, h𝓖wt⟩ := hfing Sf hSf
    rw [htoFfin Sf hSV]
    refine ⟨by rw [← hVcoe]; exact_mod_cast hSV, by rw [← hVcoe]; exact_mod_cast hfV,
      by rw [Set.ncard_coe_finset, ← hVcoe, Set.ncard_coe_finset]; exact hcard,
      Hypergraph.ofFinset (ff Sf) 𝓖 h𝓖sub, rfl, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨E, hE, rfl⟩ := Hypergraph.mem_edgeSet_ofFinset.1 he
      rw [Set.ncard_coe_finset]
      exact h𝓖two E hE
    · intro e he
      have heV := Hypergraph.subset_vertexSet_of_mem_edgeSet he.1
      rw [← htoF e heV] at he ⊢
      obtain ⟨E, hE, hEe⟩ := h𝓖cov (toF e) ((hmem𝓗₀ _).2 he.1) (Finset.coe_subset.1 he.2)
      exact ⟨(E : Set α), Hypergraph.mem_edgeSet_ofFinset.2 ⟨E, hE, rfl⟩, by exact_mod_cast hEe⟩
    · rw [Hypergraph.weight_ofFinset, Set.ncard_coe_finset]
      exact h𝓖wt

/-- **The cover container lemma** (Theorem A of Campos and Samotij), derived from the
interpolating container lemma (Theorem E) as in Section 5 of the paper.

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V` and let `0 < p ≤ 1 / (8 r²)`.
There is a container family with fingerprints such that every fingerprint `S` has at most
`8 r² p |V|` elements, and for every fingerprint `S` the hypergraph `H[C]`, where `C` is the
container of `S`, is covered by a hypergraph `G` on `C` of `p`-weight at most `p |C|`, all of whose
edges have at least two vertices. -/
theorem exists_containers_cover_two_le {α : Type*} {H : Hypergraph α} (hV : V(H).Finite)
    {r : ℕ} (hH : H.IsUniform r) {p : ℝ} (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      S.ncard ≤ 8 * r ^ 2 * p * V(H).ncard ∧
      ∃ G : Hypergraph α, V(G) = F.container S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
        G.Covers (H.induce (F.container S)) ∧ G.weight p ≤ p * (F.container S).ncard := by
  obtain ⟨𝒮, g, f, hmain, hrest⟩ := exists_containers_cover_two_le_raw hV hH hp₀ hp
  exact ⟨{
    fingerprints := 𝒮
    fingerprint := g
    fingerprint_subset_vertexSet := fun S hS ↦ (hrest S hS).1
    fingerprint_mem := fun I hI ↦ (hmain I hI).1
    fingerprint_subset := fun I hI ↦ (hmain I hI).2.1
    container := f
    container_subset_vertexSet := fun S hS ↦ (hrest S hS).2.1
    subset_container := fun I hI ↦ (hmain I hI).2.2
  }, fun S hS ↦ (hrest S hS).2.2⟩

/-- `Hypergraph.exists_containers_cover_two_le`, stated with Mathlib's `Hypergraph` API alone. -/
theorem exists_fingerprints_containers_cover_two_le {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {s : ℕ} (hH : ∀ e ∈ E(H), e.ncard = s) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ 1 / (8 * s ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ S.ncard ≤ 8 * s ^ 2 * p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∑ᶠ e ∈ E(G), p ^ e.ncard ≤ p * (f S).ncard := by
  obtain ⟨F, hF⟩ := exists_containers_cover_two_le hV hH hp₀ hp
  refine ⟨F.fingerprints, F.fingerprint, F.container, ?_, ?_⟩
  · intro I hIV hI
    exact ⟨F.fingerprint_mem I ⟨hIV, hI⟩, F.sandwich ⟨hIV, hI⟩⟩
  · intro S hS
    obtain ⟨hcard, G, hGV, hG2, hGcov, hGwt⟩ := hF S hS
    exact ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hcard, G, hGV,
      hG2, fun e he hsub ↦ hGcov e ⟨he, hsub⟩, hGwt⟩

end Hypergraph
