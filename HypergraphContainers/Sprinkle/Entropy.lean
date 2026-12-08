/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Hypergraph.RandomSet
import HypergraphContainers.Probability.Distributions.SetBernoulli
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The density of a decreasing family bounds its probability from below

This file proves Proposition 2.2 of Campos and Samotij, *Towards an optimal hypergraph container
lemma*, Combinatorica 46, article 24 (2026). Let `V_p` be the random subset `setBer(u, p)` of a
finite set `u` and let `𝓘` be a lower set. Then
`(#u - 𝔼[#V_p ; V_p ∈ 𝓘] / (p * ℙ(V_p ∈ 𝓘))) * log (1 - p) ≤ log ℙ(V_p ∈ 𝓘)`.
If `V_p`, conditioned on lying in `𝓘`, is nearly as large as it is unconditionally, then it lies in
`𝓘` with high probability.

Applied to the independent sets of a hypergraph `G`, this turns the hardcore condition of Theorem E
into the lower bound `(1 - p) ^ (δ * #V(G)) ≤ ℙ(V_p ∈ ℐ(G))`. Comparing it with the hardcore
condition at an independent set `U` bounds the number of singleton edges of `∂*_U G`.

## Main statements

* `ProbabilityTheory.mul_log_one_sub_le_mul_log_setBernoulli_real`: Proposition 2.2, with the
  denominator cleared and the expected size written as `∑ᶠ v ∈ u, ℙ(v ∈ V_p ∈ 𝓘)`.
* `HypergraphContainers.Sprinkle.mul_log_one_sub_le_log_setBernoulli_real_indepSets`: under the
  hardcore condition, `(1 - p) ^ (δ * #V(G)) ≤ ℙ(V_p ∈ ℐ(G))`.
* `HypergraphContainers.Sprinkle.ncard_setOf_singleton_mem_sdiff_le`: under the hardcore condition,
  `∂*_U G` has at most `δ * #V(G) + 2 * δ / p * #U` singleton edges.

## Implementation notes

The proof of Proposition 2.2 is by induction on `u`. Splitting on whether a vertex `v` lies in
`V_p` writes `ℙ(V_p ∈ 𝓘) = A + B` with `A = (1 - p) * Z₀` and `B = p * Z₁`, where `Z₀` and `Z₁` are
the probabilities of `𝓘` and of `{K | insert v K ∈ 𝓘}` on the smaller ground set. The identity
`(A + B) * log (A + B) = A * log A + B * log B + (A + B) * binEntropy (B / (A + B))` reduces the
induction step to the fact that `binEntropy u / u` is nonincreasing, which follows from the
concavity of the binary entropy. Since `𝓘` is a lower set, `Z₁ ≤ Z₀`, which is exactly the bound
`B / (A + B) ≤ p` needed to apply it.
-/

public section

open MeasureTheory ProbabilityTheory Set

/-! ### The binary entropy and the induction step -/

/-- Since the binary entropy is concave and vanishes at `0`, the ratio `binEntropy u / u` is
nonincreasing. -/
private lemma mul_binEntropy_le {p u : ℝ} (hu₀ : 0 ≤ u) (hup : u ≤ p) (hp₁ : p ≤ 1) :
    u * Real.binEntropy p ≤ p * Real.binEntropy u := by
  rcases hu₀.eq_or_lt with rfl | hu
  · simp
  have hp : 0 < p := hu.trans_le hup
  have h := Real.strictConcave_binEntropy.concaveOn.2 (left_mem_Icc.2 zero_le_one) ⟨hp.le, hp₁⟩
    (sub_nonneg.2 ((div_le_one hp).2 hup)) (div_nonneg hu₀ hp.le) (sub_add_cancel 1 (u / p))
  simp only [smul_eq_mul, Real.binEntropy_zero, mul_zero, zero_add, div_mul_cancel₀ u hp.ne'] at h
  rwa [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ p] at h

/-- Splitting `a + b` into its two parts costs exactly the binary entropy of the split. -/
private lemma negMulLog_add_negMulLog {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b =
      Real.negMulLog (a + b) + (a + b) * Real.binEntropy (b / (a + b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    simp
  have ha' := Real.negMulLog_mul (a + b) (a / (a + b))
  have hb' := Real.negMulLog_mul (a + b) (b / (a + b))
  rw [mul_div_cancel₀ _ h.ne'] at ha' hb'
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, one_sub_div h.ne', add_sub_cancel_right]
  linear_combination ha' + hb' +
    Real.negMulLog (a + b) * (by field_simp : a / (a + b) + b / (a + b) = 1)

/-- If `0 ≤ Z₁ ≤ Z₀`, then the share `u = p * Z₁ / ((1 - p) * Z₀ + p * Z₁)` is at most `p`, so
`u * binEntropy p ≤ p * binEntropy u`. This is that inequality multiplied by
`(1 - p) * Z₀ + p * Z₁`. -/
private lemma mul_binEntropy_le_mul_binEntropy_div {p Z₀ Z₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hZ₁ : 0 ≤ Z₁) (hZ : Z₁ ≤ Z₀) :
    p * Z₁ * Real.binEntropy p ≤
      ((1 - p) * Z₀ + p * Z₁) * (p * Real.binEntropy (p * Z₁ / ((1 - p) * Z₀ + p * Z₁))) := by
  have hs : 0 ≤ (1 - p) * Z₀ + p * Z₁ := by nlinarith
  have hu : p * Z₁ ≤ p * ((1 - p) * Z₀ + p * Z₁) := by
    nlinarith [mul_nonneg (mul_nonneg hp₀ (sub_nonneg.2 hp₁)) (sub_nonneg.2 hZ)]
  have h := mul_le_mul_of_nonneg_left (mul_binEntropy_le (div_nonneg (mul_nonneg hp₀ hZ₁) hs)
    (div_le_of_le_mul₀ hs hp₀ hu) hp₁) hs
  rwa [← mul_assoc, mul_div_cancel_of_imp' fun h ↦ by nlinarith] at h

/-- The induction step of Proposition 2.2: splitting on a vertex `v`, the probability is
`(1 - p) * Z₀ + p * Z₁` and the expected size is `(1 - p) * M₀ + p * (M₁ + Z₁)`, where the
subscripts `0` and `1` refer to the families of sets avoiding and containing `v`. -/
private lemma mul_log_one_sub_le_mul_log_add {p n Z₀ Z₁ M₀ M₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hZ₁ : 0 ≤ Z₁) (hZ : Z₁ ≤ Z₀)
    (h₀ : (n * (p * Z₀) - M₀) * Real.log (1 - p) ≤ p * Z₀ * Real.log Z₀)
    (h₁ : (n * (p * Z₁) - M₁) * Real.log (1 - p) ≤ p * Z₁ * Real.log Z₁) :
    ((n + 1) * (p * ((1 - p) * Z₀ + p * Z₁)) - ((1 - p) * M₀ + p * (M₁ + Z₁))) *
        Real.log (1 - p) ≤
      p * ((1 - p) * Z₀ + p * Z₁) * Real.log ((1 - p) * Z₀ + p * Z₁) := by
  have hI := negMulLog_add_negMulLog (mul_nonneg (sub_nonneg.2 hp₁) (hZ₁.trans hZ))
    (mul_nonneg hp₀ hZ₁)
  have hA := Real.negMulLog_mul (1 - p) Z₀
  have hB := Real.negMulLog_mul p Z₁
  have hH := Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p
  simp only [Real.negMulLog] at hI hA hB hH
  linear_combination mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hp₁) +
    mul_le_mul_of_nonneg_left h₁ hp₀ + mul_binEntropy_le_mul_binEntropy_div hp₀ hp₁ hZ₁ hZ -
    p * hI + p * hA + p * hB - p * Z₁ * hH

/-! ### Proposition 2.2 -/

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι] {w : Set ι} {v : ι}

/-- Splitting on whether `v ∈ V_p`: for `v ∉ w`, the probability of `𝓐` under
`setBer(insert v w, p)` is `(1 - p) * ℙ_w(𝓐) + p * ℙ_w({K | insert v K ∈ 𝓐})`. -/
private lemma setBernoulli_real_insert (hw : w.Finite) (hv : v ∉ w) (p : unitInterval)
    (𝓐 : Set (Set ι)) :
    setBer(insert v w, p).real 𝓐 =
      (1 - p) * setBer(w, p).real 𝓐 + p * setBer(w, p).real {K | insert v K ∈ 𝓐} := by
  rw [← setBernoulli_real_inter_add_sdiff (hw.insert v) p 𝓐 {J | v ∈ J},
    (by ext; simp : 𝓐 ∩ {J | v ∈ J} = {J ∈ 𝓐 | {v} ⊆ J}),
    setBernoulli_real_sep_subset_eq_pow_mul (hw.insert v) (singleton_subset_iff.2 (mem_insert v w)),
    insert_sdiff_self_of_notMem hv,
    setBernoulli_real_congr (u := insert v w) (𝓑 := {J ∈ 𝓐 | J ⊆ w}) fun J hJ ↦ by grind,
    setBernoulli_real_eq_pow_mul (hw.insert v) (subset_insert v w) (𝓐 := {J ∈ 𝓐 | J ⊆ w})
      (fun _ hJ ↦ hJ.2),
    insert_sdiff_eq_singleton hv,
    setBernoulli_real_congr (u := w) (𝓐 := {J ∈ 𝓐 | J ⊆ w}) (𝓑 := 𝓐) fun J hJ ↦ by grind]
  simp [union_singleton, add_comm]

/-- Splitting on whether `v ∈ V_p`, the expected size of `V_p` on `𝓘` becomes
`(1 - p) * M₀ + p * (M₁ + Z₁)`, where `M₀` and `M₁` are the expected sizes of the `p`-random subset
of `w` on `𝓘` and on `{K | insert v K ∈ 𝓘}`, and `Z₁` is the probability of the latter. -/
private lemma finsum_setBernoulli_real_insert (hw : w.Finite) (hv : v ∉ w) (p : unitInterval)
    (𝓘 : Set (Set ι)) :
    ∑ᶠ x ∈ insert v w, setBer(insert v w, p).real {J ∈ 𝓘 | x ∈ J} =
      (1 - p) * ∑ᶠ x ∈ w, setBer(w, p).real {J ∈ 𝓘 | x ∈ J} +
        p * (∑ᶠ x ∈ w, setBer(w, p).real {J ∈ {K | insert v K ∈ 𝓘} | x ∈ J} +
          setBer(w, p).real {K | insert v K ∈ 𝓘}) := by
  rw [finsum_mem_insert _ hv hw, finsum_mem_congr rfl fun x _ ↦ setBernoulli_real_insert hw hv p _,
    finsum_mem_add_distrib hw, ← mul_finsum_mem, ← mul_finsum_mem, setBernoulli_real_insert hw hv,
    setBernoulli_real_congr (u := w) (𝓐 := {J ∈ 𝓘 | v ∈ J}) (𝓑 := ∅) fun J hJ ↦ by grind,
    finsum_mem_congr rfl fun x _ ↦ setBernoulli_real_congr (u := w)
      (𝓐 := {K | insert v K ∈ {J ∈ 𝓘 | x ∈ J}}) (𝓑 := {J ∈ {K | insert v K ∈ 𝓘} | x ∈ J})
      fun K _ ↦ by grind]
  simp
  ring

/-- **Proposition 2.2 of Campos and Samotij.** Let `𝓘` be a lower set and let `V_p` be the random
subset `setBer(u, p)` of a finite set `u`. Then
`(#u - 𝔼[#V_p ; V_p ∈ 𝓘] / (p * ℙ(V_p ∈ 𝓘))) * log (1 - p) ≤ log ℙ(V_p ∈ 𝓘)`. It is stated with
the denominator cleared, and with the expected size of `V_p` on `𝓘` written as the sum over
`v ∈ u` of `ℙ(v ∈ V_p ∈ 𝓘)`. -/
theorem mul_log_one_sub_le_mul_log_setBernoulli_real {u : Set ι} (hu : u.Finite)
    {𝓘 : Set (Set ι)} (h𝓘 : IsLowerSet 𝓘) (p : unitInterval) :
    (u.ncard * ((p : ℝ) * setBer(u, p).real 𝓘) - ∑ᶠ v ∈ u, setBer(u, p).real {J ∈ 𝓘 | v ∈ J}) *
        Real.log (1 - p) ≤
      p * setBer(u, p).real 𝓘 * Real.log (setBer(u, p).real 𝓘) := by
  induction u, hu using Set.Finite.induction_on generalizing 𝓘 with
  | empty =>
    rw [setBernoulli_real_congr (𝓑 := {_J | ∅ ∈ 𝓘}) fun J hJ ↦ by simp [subset_empty_iff.1 hJ]]
    by_cases h : ∅ ∈ 𝓘 <;> simp [h]
  | @insert v w hv hw ih =>
    rw [finsum_setBernoulli_real_insert hw hv, setBernoulli_real_insert hw hv,
      ncard_insert_of_notMem hv hw]
    push_cast
    exact mul_log_one_sub_le_mul_log_add p.2.1 p.2.2 measureReal_nonneg
      (setBernoulli_real_mono fun K _ hK ↦ h𝓘 (subset_insert v K) hK) (ih h𝓘)
      (ih fun _ _ hKK' hK ↦ h𝓘 (insert_subset_insert hKK') hK)

end ProbabilityTheory

/-! ### Singleton edges under the hardcore condition -/

/-- For `0 ≤ δ ≤ 1 / 2`, the estimate `-(2 * δ) ≤ log (1 - δ)` holds. -/
private lemma neg_two_mul_le_log_one_sub {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    -(2 * δ) ≤ Real.log (1 - δ) := by
  have h : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith [Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - δ)]

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*} {G : Hypergraph α} {p : unitInterval} {δ : ℝ}

/-- If `∅` is not an edge of `G` and `p < 1`, then `V_p` is independent with positive
probability. -/
private lemma setBernoulli_real_indepSets_pos [Countable α] (hV : V(G).Finite) (h : ∅ ∉ E(G))
    (hp₁ : (p : ℝ) < 1) :
    0 < setBer(V(G), p).real G.indepSets := by
  have h₀ : ∅ ∈ G.indepSets := ⟨empty_subset _, fun e he he₀ ↦ h (subset_empty_iff.1 he₀ ▸ he)⟩
  grw [← measureReal_mono (singleton_subset_iff.2 h₀),
    setBernoulli_real_singleton p (empty_subset _) hV]
  simp only [ncard_empty, pow_zero, one_mul, sdiff_empty]
  exact pow_pos (sub_pos.2 hp₁) _

/-- The hardcore condition at the singletons makes `V_p` dense conditioned on being independent:
the expected size of `V_p` on `ℐ(G)` is at least `(1 - δ) * p * #V(G) * ℙ(ℐ(G))`. -/
private lemma mul_le_finsum_setBernoulli_real_sep_mem (hV : V(G).Finite)
    (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J}) :
    (1 - δ) * p * V(G).ncard * setBer(V(G), p).real G.indepSets ≤
      ∑ᶠ v ∈ V(G), setBer(V(G), p).real {J ∈ G.indepSets | v ∈ J} := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hV, ncard_eq_toFinset_card _ hV]
  have h := Finset.card_nsmul_le_sum hV.toFinset
    (fun v ↦ setBer(V(G), p).real {J ∈ G.indepSets | v ∈ J})
    ((1 - δ) * p * setBer(V(G), p).real G.indepSets) fun v hv ↦ ?_
  · rw [nsmul_eq_mul] at h
    linarith
  have hv' : G.IsIndep {v} := ⟨singleton_subset_iff.2 (hV.mem_toFinset.1 hv), fun e he hev ↦ by
    rcases subset_singleton_iff_eq.1 hev with rfl | rfl <;> simpa using hG2 _ he⟩
  simpa using hhc {v} hv'

/-- **The hardcore condition bounds the probability of independence from below.** By
Proposition 2.2, `(1 - p) ^ (δ * #V(G)) ≤ ℙ(V_p ∈ ℐ(G))`, written with logarithms. -/
lemma mul_log_one_sub_le_log_setBernoulli_real_indepSets [Countable α] (hV : V(G).Finite)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J}) :
    δ * V(G).ncard * Real.log (1 - p) ≤ Real.log (setBer(V(G), p).real G.indepSets) := by
  have hZ := setBernoulli_real_indepSets_pos hV (fun h ↦ by simpa using hG2 ∅ h) hp₁
  refine le_of_mul_le_mul_left ?_ (mul_pos hp₀ hZ)
  nlinarith [mul_le_finsum_setBernoulli_real_sep_mem hV hG2 hhc,
    mul_log_one_sub_le_mul_log_setBernoulli_real hV G.isLowerSet_indepSets p,
    Real.log_neg (sub_pos.2 hp₁) (by linarith : 1 - (p : ℝ) < 1)]

/-- The hardcore condition at `U`, together with the singleton edges of `∂*_U G`, gives
`(1 - δ) ^ #U * ℙ(V_p ∈ ℐ(G)) ≤ (1 - p) ^ #{v | {v} ∈ E(∂*_U G)}`. -/
private lemma one_sub_pow_mul_setBernoulli_real_indepSets_le [Countable α] (hV : V(G).Finite)
    (hp₀ : 0 < (p : ℝ))
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    {U : Set α} (hU : G.IsIndep U) :
    (1 - δ) ^ U.ncard * setBer(V(G), p).real G.indepSets ≤
      (1 - p) ^ {v | {v} ∈ E(G.sdiff U)}.ncard := by
  have h := hhc U hU
  rw [setBernoulli_real_sep_indepSets_eq_pow_mul hV hU.subset_vertexSet, ← sdiff_vertexSet] at h
  refine le_of_mul_le_mul_left ?_ (pow_pos hp₀ U.ncard)
  grw [← setBernoulli_real_indepSets_le_one_sub_pow hV.sdiff]
  linarith

/-- **The hardcore condition controls the singleton edges.** Let `G` be a hypergraph all of whose
edges have at least two vertices and which satisfies the hardcore condition of Theorem E with
parameter `δ`. For every independent set `U`, the hypergraph `∂*_U G` has at most
`δ * #V(G) + 2 * δ / p * #U` singleton edges.

The hardcore condition applied to singletons says that `V_p` is dense conditioned on being
independent, so Proposition 2.2 makes `ℙ(V_p ∈ ℐ(G))` at least `(1 - p) ^ (δ * #V(G))`. Applied to
`U` it says that `ℙ(V_p ∈ ℐ(∂*_U G))` is at least `(1 - δ) ^ #U` times that, while a hypergraph
with `σ` singleton edges has independence probability at most `(1 - p) ^ σ`. -/
lemma ncard_setOf_singleton_mem_sdiff_le [Countable α] {G : Hypergraph α} (hV : V(G).Finite)
    {p : unitInterval} {δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    {U : Set α} (hU : G.IsIndep U) :
    {v | {v} ∈ E(G.sdiff U)}.ncard ≤ δ * V(G).ncard + 2 * δ / p * U.ncard := by
  rw [← unitInterval.coe_pos] at hp₀
  rw [← unitInterval.coe_lt_one] at hp₁
  have hZ := setBernoulli_real_indepSets_pos hV (fun h ↦ by simpa using hG2 ∅ h) hp₁
  have h := Real.log_le_log (mul_pos (pow_pos (by linarith) _) hZ)
    (one_sub_pow_mul_setBernoulli_real_indepSets_le hV hp₀ hhc hU)
  rw [Real.log_mul (pow_ne_zero _ (by linarith)) hZ.ne', Real.log_pow, Real.log_pow] at h
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hp₀]
  rcases le_total ({v | {v} ∈ E(G.sdiff U)}.ncard : ℝ) (δ * V(G).ncard) with hσ | hσ
  · nlinarith [mul_le_mul_of_nonneg_right hσ hp₀.le]
  · nlinarith [mul_le_mul_of_nonneg_left (neg_two_mul_le_log_one_sub hδ₀.le hδ)
      (Nat.cast_nonneg (α := ℝ) U.ncard), mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (sub_pos.2 hp₁)) (sub_nonneg.2 hσ),
      mul_log_one_sub_le_log_setBernoulli_real_indepSets hV hp₀ hp₁ hG2 hhc]

end HypergraphContainers.Sprinkle

end
