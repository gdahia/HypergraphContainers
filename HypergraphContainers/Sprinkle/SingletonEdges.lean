/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Hypergraph.RandomSet

/-!
# Singleton edges under the hardcore condition

Let `G` be a hypergraph all of whose edges have at least two vertices and which satisfies the
hardcore condition of Theorem E of Campos and Samotij. By Proposition 2.2 of Campos and Samotij,
`(1 - p) ^ (δ * #V(G)) ≤ ℙ(V_p ∈ ℐ(G))`. Comparing this bound with the hardcore condition at an
independent set `U` bounds the number of singleton edges of `∂*_U G`.

## Main statements

* `HypergraphContainers.Sprinkle.ncard_setOf_singleton_mem_sdiff_le`: under the hardcore condition,
  `∂*_U G` has at most `δ * #V(G) + 2 * δ / p * #U` singleton edges.
-/

public section

open MeasureTheory ProbabilityTheory Set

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
`U` it says that `ℙ(V_p ∈ ℐ(∂*_U G))` is at least `(1 - δ) ^ #U` times that, while a hypergraph with
`σ` singleton edges has independence probability at most `(1 - p) ^ σ`. -/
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
