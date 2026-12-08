/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Sprinkle.Switch
import HypergraphContainers.Hypergraph.RandomSet
import HypergraphContainers.Probability.Distributions.SetBernoulli
import HypergraphContainers.Sprinkle.SingletonEdges

/-!
# One round of sprinkling

This file assembles the estimates of `HypergraphContainers.Sprinkle.Switch` and
`HypergraphContainers.Sprinkle.SingletonEdges` into one round of sprinkling. Let `G` be a hypergraph
satisfying the hardcore condition of Theorem E, let `U` be an independent set of `G`, and let `G'`
be a hypergraph whose edges are edges of `∂*_U G` with at most `k` vertices. Averaging over the
`p`-random independent sets `X` of `∂*_U G` produces an `X` for which the minimal fragments that
refine `G'` and keep more than `k'` vertices have small `q`-weight, and which is itself not too
large.

## Main statements

* `HypergraphContainers.Sprinkle.sum_coeff_le`: the coefficients of the switching estimate.
* `HypergraphContainers.Sprinkle.exists_round`: one round of sprinkling.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Hypergraph

variable {α : Type*} {G : Hypergraph α} {T U X : Set α}

/-- The empty set is not an edge of `∂*_U G` when `U` is independent in `G`. -/
lemma IsIndep.empty_notMem_edgeSet_sdiff (hU : G.IsIndep U) : ∅ ∉ E(G.sdiff U) :=
  fun ⟨_, he, heU⟩ ↦ hU.not_subset he (sdiff_eq_empty.1 heU)

/-- A minimal fragment of `∂*_U G` with respect to `X` is an edge of `∂*_(X ∪ U) G`. -/
lemma mem_edgeSet_sdiff_of_mem_minimalFragments_sdiff
    (hT : T ∈ E((G.sdiff U).minimalFragments X)) : T ∈ E(G.sdiff (X ∪ U)) := by
  obtain ⟨_, ⟨e, he, rfl⟩, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT
  exact ⟨e, he, by rw [sdiff_sdiff, union_comm]⟩

end Hypergraph

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*} {G G' K : Hypergraph α} {p : unitInterval} {q δ : ℝ} {U X : Set α} {k k' : ℕ}

/-- With `p = 32 * q`, the coefficients of the switching estimate, summed over the edge sizes that a
single round removes, are at most `4 / 2 ^ k`. -/
lemma sum_coeff_le {n : ℕ} (hkk' : k' < k) (hd6 : 6 * (k - k') ≤ 3 * k + 3)
    (hnk : (n + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1)) :
    ∑ t ∈ Finset.Icc (k' + 1) k, (1 / 32 : ℝ) ^ (t - 1) * (n + 1) ^ (k - t) ≤ 4 / 2 ^ k := by
  have hterm : ∀ t ∈ Finset.Icc (k' + 1) k,
      (1 / 32 : ℝ) ^ (t - 1) * (n + 1) ^ (k - t) ≤ (1 / 32) ^ k' * 2 ^ (k - 1) := by
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.1 ht
    refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) ?_
      (by positivity) (by positivity)
    grw [pow_le_pow_right₀ (by simp : (1 : ℝ) ≤ n + 1) (by omega : k - t ≤ k - k' - 1)]
    exact_mod_cast hnk
  grw [Finset.sum_le_card_nsmul _ _ _ hterm, Nat.card_Icc, nsmul_eq_mul,
    (by omega : k + 1 - (k' + 1) = k - k')]
  have h32 : (1 / 32 : ℝ) ^ k' = 1 / 2 ^ (5 * k') := by
    rw [div_pow, one_pow, pow_mul]
    norm_num
  calc ((k - k' : ℕ) : ℝ) * ((1 / 32) ^ k' * 2 ^ (k - 1))
      ≤ 2 ^ (k - k') * ((1 / 32) ^ k' * 2 ^ (k - 1)) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self.le
    _ = 2 ^ (k - k' + (k - 1) + k) / 2 ^ (5 * k') / 2 ^ k := by
        rw [h32, pow_add, pow_add]
        field_simp
    _ ≤ 2 ^ (2 + 5 * k') / 2 ^ (5 * k') / 2 ^ k := by
        gcongr ?_ / _ / _
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 4 / 2 ^ k := by
        rw [pow_add]
        field_simp
        norm_num

/-- A sum over a finite set is monotone in the summand. -/
private lemma finsum_mem_le_finsum_mem {β : Type*} {s : Set β} (hs : s.Finite) {f g : β → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ᶠ x ∈ s, f x ≤ ∑ᶠ x ∈ s, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
  exact Finset.sum_le_sum fun x hx ↦ h x (hs.mem_toFinset.1 hx)

/-- A hypergraph with finitely many vertices has finitely many independent sets. -/
private lemma finite_indepSets (hV : V(K).Finite) : K.indepSets.Finite :=
  hV.finite_subsets.subset fun _ hX ↦ IsIndep.subset_vertexSet hX

/-- The weight of a hypergraph whose edges all have `t` vertices. -/
private lemma weight_slice (hG : E(G).Finite) (q : ℝ) (t : ℕ) :
    (G.slice t).weight q = q ^ t * E(G.slice t).ncard := by
  have hfin : E(G.slice t).Finite := hG.subset fun _ he ↦ (mem_edgeSet_slice.1 he).1
  rw [weight, finsum_mem_congr (g := fun _ ↦ q ^ t) rfl
    fun e he ↦ by rw [(mem_edgeSet_slice.1 he).2], finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card _ hfin, mul_comm]

/-- The refined fragments have at most `k` vertices when the edges of `G'` do. -/
private lemma ncard_le_of_mem_refinedFragments (hV : V(K).Finite) (hG' : E(G') ⊆ E(K))
    (hk : ∀ e ∈ E(G'), e.ncard ≤ k) {T : Set α} (hT : T ∈ E(refinedFragments K G' X)) :
    T.ncard ≤ k := by
  obtain ⟨-, T', hT', hTT'⟩ := hT
  obtain ⟨e, he, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT'
  grw [ncard_le_ncard (hTT'.trans sdiff_subset)
    (hV.subset (subset_vertexSet_of_mem_edgeSet (hG' he))), hk e he]

/-- The `q`-weight of the refined fragments with more than `k'` vertices, split by size. -/
private lemma weight_restrict_refinedFragments_le (hV : V(K).Finite) (hq₀ : 0 ≤ q)
    (hG' : E(G') ⊆ E(K)) (hk : ∀ e ∈ E(G'), e.ncard ≤ k) (X : Set α) :
    ((refinedFragments K G' X).restrict {e | k' < e.ncard}).weight q ≤
      ∑ t ∈ Finset.Icc (k' + 1) k, q ^ t * E((refinedFragments K G' X).slice t).ncard := by
  have hE : E(refinedFragments K G' X).Finite := finite_edgeSet (hV.subset sdiff_subset)
  have hE' : E((refinedFragments K G' X).restrict {e | k' < e.ncard}).Finite :=
    hE.subset fun _ he ↦ (mem_edgeSet_restrict.1 he).1
  have hsize : ∀ e ∈ E((refinedFragments K G' X).restrict {e | k' < e.ncard}),
      e.ncard ∈ Finset.Icc (k' + 1) k := by
    rintro e ⟨he, hek'⟩
    exact Finset.mem_Icc.2 ⟨hek', ncard_le_of_mem_refinedFragments hV hG' hk he⟩
  rw [← sum_weight_slice hE' hsize]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [weight_slice hE']
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq₀ t)
  have hsub : E(((refinedFragments K G' X).restrict {e | k' < e.ncard}).slice t) ⊆
      E((refinedFragments K G' X).slice t) := by
    rintro e ⟨⟨he, -⟩, het⟩
    exact ⟨he, het⟩
  exact_mod_cast ncard_le_ncard hsub (hE.subset fun _ he ↦ (mem_edgeSet_slice.1 he).1)

variable [Countable α]

/-- The expectation of an affine function of the size of the `p`-random subset of `V(K)`, on the
event that it is independent. -/
private lemma finsum_mem_indepSets_mul_add_le (hV : V(K).Finite) (p : unitInterval) {c₀ c₁ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    ∑ᶠ X ∈ K.indepSets, setBer(V(K), p).real {X} * (c₀ + c₁ * X.ncard) ≤
      (c₀ + c₁ * (p * V(K).ncard)) * setBer(V(K), p).real K.indepSets := by
  rw [finsum_mem_congr rfl fun X _ ↦ (by ring : setBer(V(K), p).real {X} * (c₀ + c₁ * X.ncard) =
      setBer(V(K), p).real {X} * c₀ + c₁ * (X.ncard * setBer(V(K), p).real {X})),
    finsum_mem_add_distrib (finite_indepSets hV), ← finsum_mem_mul, ← mul_finsum_mem,
    ← setBernoulli_real_eq_finsum hV]
  grw [finsum_mem_indepSets_ncard_mul_setBernoulli_real_le hV]
  exact le_of_eq (by ring)

/-- **Averaging.** If the expectation of `f` on the event that the `p`-random subset of `V(K)` is
independent is at most `B` times its probability, then `f X ≤ B` for some independent set `X`. -/
private lemma exists_isIndep_le_of_finsum_le (hV : V(K).Finite) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hK : ∅ ∉ E(K)) {f : Set α → ℝ} {B : ℝ}
    (h : ∑ᶠ X ∈ K.indepSets, setBer(V(K), p).real {X} * f X ≤
      B * setBer(V(K), p).real K.indepSets) :
    ∃ X, K.IsIndep X ∧ f X ≤ B := by
  have hfin := finite_indepSets hV
  rw [setBernoulli_real_eq_finsum hV, mul_finsum_mem, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin] at h
  have h₀ : K.IsIndep ∅ := ⟨empty_subset _, fun e he heI ↦ hK (subset_empty_iff.1 heI ▸ he)⟩
  obtain ⟨X, hX, hXB⟩ := Finset.exists_le_of_sum_le ⟨∅, hfin.mem_toFinset.2 h₀⟩ h
  rw [hfin.mem_toFinset] at hX
  have hp₁' : (p : ℝ) < 1 := hp₁
  have hpos : 0 < setBer(V(K), p).real {X} := by
    rw [setBernoulli_real_singleton p (IsIndep.subset_vertexSet hX) hV]
    exact mul_pos (pow_pos hp₀ _) (pow_pos (sub_pos.2 hp₁') _)
  exact ⟨X, hX, le_of_mul_le_mul_left (hXB.trans_eq (mul_comm _ _)) hpos⟩

/-- The singleton fragments left by a sample `X` after `U` are few. -/
private lemma ncard_setOf_singleton_mem_minimalFragments_le (hV : V(G).Finite) (hp₀ : 0 < p)
    (hp₁ : p < 1) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    (hU : G.IsIndep U) (hX : (G.sdiff U).IsIndep X) :
    {v | {v} ∈ E((G.sdiff U).minimalFragments X)}.ncard ≤
      δ * V(G).ncard + 2 * δ / p * (U.ncard + X.ncard) := by
  have hsub : {v | {v} ∈ E((G.sdiff U).minimalFragments X)} ⊆ {v | {v} ∈ E(G.sdiff (X ∪ U))} :=
    fun _ hv ↦ mem_edgeSet_sdiff_of_mem_minimalFragments_sdiff hv
  have hδp : 0 ≤ 2 * δ / p := div_nonneg (by linarith) (unitInterval.nonneg p)
  have hXU : ((X ∪ U).ncard : ℝ) ≤ U.ncard + X.ncard := by
    exact_mod_cast (ncard_union_le X U).trans_eq (add_comm _ _)
  grw [ncard_le_ncard hsub (hV.subset fun v (hv : ({v} : Set α) ∈ E(G.sdiff (X ∪ U))) ↦
      (subset_vertexSet_of_mem_edgeSet hv (mem_singleton v)).1),
    ncard_setOf_singleton_mem_sdiff_le hV hp₀ hp₁ hδ₀ hδ hG2 hhc
      ((isIndep_sdiff_iff hU.subset_vertexSet).1 hX).2, hXU]

/-- The switching estimate, summed over the sizes of the refined fragments that a round keeps. -/
private lemma finsum_mem_indepSets_mul_weight_le (hV : V(K).Finite) (hp₀ : 0 < p) (hq₀ : 0 ≤ q)
    (hpq : (p : ℝ) = 32 * q) (hkk' : k' < k) (hd6 : 6 * (k - k') ≤ 3 * k + 3)
    (hnk : (V(K).ncard + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1)) (hG' : E(G') ⊆ E(K))
    (hk : ∀ e ∈ E(G'), e.ncard ≤ k) :
    ∑ᶠ X ∈ K.indepSets, setBer(V(K), p).real {X} *
        ((refinedFragments K G' X).restrict {e | k' < e.ncard}).weight q ≤
      4 / 2 ^ k * ∑ᶠ J ∈ K.indepSets,
        setBer(V(K), p).real {J} * (q * {v | {v} ∈ E(K.minimalFragments J)}.ncard) := by
  have hfin := finite_indepSets hV
  have hS₁ : 0 ≤ ∑ᶠ J ∈ K.indepSets,
      setBer(V(K), p).real {J} * (q * {v | {v} ∈ E(K.minimalFragments J)}.ncard) :=
    finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (by positivity)
  have hswitch : ∀ t ∈ Finset.Icc (k' + 1) k, ∑ X ∈ hfin.toFinset, setBer(V(K), p).real {X} *
      (q ^ t * E((refinedFragments K G' X).slice t).ncard) ≤
        (1 / 32) ^ (t - 1) * (V(K).ncard + 1) ^ (k - t) * ∑ᶠ J ∈ K.indepSets,
          setBer(V(K), p).real {J} * (q * {v | {v} ∈ E(K.minimalFragments J)}.ncard) := by
    intro t ht
    have h := switching hV p hq₀ hG' hk (by grind : 1 ≤ t)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
    have hcard : ({T | T ⊆ V(K) ∧ T.ncard ≤ k - t}.ncard : ℝ) ≤ (V(K).ncard + 1) ^ (k - t) := by
      exact_mod_cast ncard_setOf_subset_ncard_le_le hV (k - t)
    have hq : q ^ (t - 1) = p ^ (t - 1) * (1 / 32) ^ (t - 1) := by
      rw [← mul_pow]
      congr 1
      linarith
    refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos hp₀ (t - 1))
    rw [hq, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    exact pow_nonneg (unitInterval.nonneg p) _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  grw [Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left
    (weight_restrict_refinedFragments_le hV hq₀ hG' hk X) measureReal_nonneg]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  grw [Finset.sum_le_sum hswitch, ← Finset.sum_mul, sum_coeff_le hkk' hd6 hnk]

/-- **One round of sprinkling.** Let `G` satisfy the hardcore condition of Theorem E, let `U` be an
independent set of `G` with `#U ≤ Ψ`, and let `G'` be a hypergraph whose edges are edges of
`∂*_U G` with at most `k` vertices. There is an independent set `X` of `∂*_U G` for which the
refined fragments with more than `k'` vertices have small `q`-weight, and which is itself not too
large.

The two competing effects are balanced by the auxiliary weight `κ`: a large sample makes the
present round cheap but the later rounds expensive. -/
theorem exists_round (hV : V(G).Finite) (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hpq : (p : ℝ) = 32 * q) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) (hkk' : k' < k)
    (hd6 : 6 * (k - k') ≤ 3 * k + 3) (hnk : (V(G).ncard + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1))
    (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    (hU : G.IsIndep U) {Ψ : ℝ} (hΨ : U.ncard ≤ Ψ) (hG' : E(G') ⊆ E(G.sdiff U))
    (hk : ∀ e ∈ E(G'), e.ncard ≤ k) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ X, (G.sdiff U).IsIndep X ∧
      ((refinedFragments (G.sdiff U) G' X).restrict {e | k' < e.ncard}).weight q + κ * X.ncard ≤
        4 / 2 ^ k * (q * (3 * δ * V(G).ncard + 2 * δ / p * Ψ)) + κ * (p * V(G).ncard) := by
  have hVK : V(G.sdiff U).Finite := hV.subset sdiff_subset
  have hcardℕ : V(G.sdiff U).ncard ≤ V(G).ncard := ncard_le_ncard sdiff_subset hV
  have hcard : (V(G.sdiff U).ncard : ℝ) ≤ V(G).ncard := by exact_mod_cast hcardℕ
  have hp : (0 : ℝ) < p := hp₀
  have hδp : 0 ≤ 2 * δ / p := div_nonneg (by linarith) hp.le
  have hS₁ : ∑ᶠ J ∈ (G.sdiff U).indepSets, setBer(V(G.sdiff U), p).real {J} *
        (q * {v | {v} ∈ E((G.sdiff U).minimalFragments J)}.ncard) ≤
      q * (3 * δ * V(G).ncard + 2 * δ / p * Ψ) *
        setBer(V(G.sdiff U), p).real (G.sdiff U).indepSets := by
    grw [finsum_mem_le_finsum_mem (finite_indepSets hVK)
      (g := fun J ↦ setBer(V(G.sdiff U), p).real {J} *
        (q * (δ * V(G).ncard + 2 * δ / p * Ψ) + q * (2 * δ / p) * J.ncard)) fun J hJ ↦ ?_,
      finsum_mem_indepSets_mul_add_le hVK p (by positivity)]
    · have : q * (2 * δ / p) * (p * V(G.sdiff U).ncard) = 2 * q * δ * V(G.sdiff U).ncard := by
        field_simp
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      nlinarith [mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 2 * q * δ)]
    · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      grw [ncard_setOf_singleton_mem_minimalFragments_le hV hp₀ hp₁ hδ₀ hδ hG2 hhc hU hJ, hΨ]
      exact le_of_eq (by ring)
  refine exists_isIndep_le_of_finsum_le hVK hp₀ hp₁ hU.empty_notMem_edgeSet_sdiff ?_
  rw [finsum_mem_congr rfl fun X _ ↦ (by ring : setBer(V(G.sdiff U), p).real {X} *
      (((refinedFragments (G.sdiff U) G' X).restrict {e | k' < e.ncard}).weight q + κ * X.ncard) =
      setBer(V(G.sdiff U), p).real {X} *
        ((refinedFragments (G.sdiff U) G' X).restrict {e | k' < e.ncard}).weight q +
      setBer(V(G.sdiff U), p).real {X} * (0 + κ * X.ncard)),
    finsum_mem_add_distrib (finite_indepSets hVK)]
  grw [finsum_mem_indepSets_mul_weight_le hVK hp₀ hq₀.le hpq hkk' hd6
      ((Nat.pow_le_pow_left (Nat.add_le_add_right hcardℕ 1) _).trans hnk) hG' hk,
    hS₁, finsum_mem_indepSets_mul_add_le hVK p hκ, hcard]
  exact le_of_eq (by ring)

end HypergraphContainers.Sprinkle
