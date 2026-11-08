/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Sprinkle.Rounds
public import HypergraphContainers.Sprinkle.Switch
import HypergraphContainers.Sprinkle.Round

/-!
# Iterating the rounds

Repeating `HypergraphContainers.Sprinkle.exists_round` shrinks the surviving edges until none is
left, and the refined fragments set aside along the way form a cover of small `q`-weight. The bound
on the number of vertices of a surviving edge decreases from `k` to `nextk L k` at each round.

## Main statements

* `HypergraphContainers.Sprinkle.refinedFragments_covers`: the refined fragments cover `K'`.
* `HypergraphContainers.Sprinkle.exists_cover_of_iterate`: the cover produced by `m` rounds, with
  `q`-weight at most `20 * m * (q * δ * #V(G))` when the process starts from the empty set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*} {G G' K : Hypergraph α} {p : unitInterval} {q δ : ℝ} {U : Set α}

/-- If `E(K') ⊆ E(K)` and `K` has finitely many edges, then the refined fragments of `K` and `K'`
with respect to `X` cover `K'`. -/
lemma refinedFragments_covers (hE : E(K).Finite) (hG' : E(G') ⊆ E(K)) (X : Set α) :
    (refinedFragments K G' X).Covers G' := by
  intro e he
  obtain ⟨T', hT', hT'e⟩ := exists_mem_minimalFragments_subset (hE.subset hG') he X
  obtain ⟨f, hf, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT'
  obtain ⟨T, hT, hTf⟩ := exists_mem_minimalFragments_subset hE (hG' hf) X
  exact ⟨T, ⟨hT, f \ X, hT', subset_sdiff.2 ⟨hTf, disjoint_of_mem_minimalFragments hT⟩⟩,
    (subset_sdiff.2 ⟨hTf, disjoint_of_mem_minimalFragments hT⟩).trans hT'e⟩

/-- A round removes at most half of the vertices of a surviving edge, plus one. -/
private lemma six_mul_sub_nextk_le {L k : ℕ} (hL : 3 ≤ L) (hk : 1 ≤ k) :
    6 * (k - nextk L k) ≤ 3 * k + 3 := by
  have := Nat.div_le_div_left (a := k - 1) hL (by norm_num)
  rw [sub_nextk hk]
  omega

private lemma pow_sub_nextk_sub_one_le {L k n : ℕ} (hk : 1 ≤ k) (hLn : n + 1 ≤ 2 ^ L) :
    (n + 1) ^ (k - nextk L k - 1) ≤ 2 ^ (k - 1) := by
  rw [sub_nextk hk, add_tsub_cancel_left]
  grw [hLn, ← pow_mul, Nat.mul_div_le]

/-- If the edges of `G'` are edges of `∂*_U G` with no vertex, then `G'` has no edges. -/
private lemma bot_covers_of_ncard_le_zero (hV : V(G).Finite) (hU : G.IsIndep U)
    (hG' : E(G') ⊆ E(G.sdiff U)) (hk : ∀ e ∈ E(G'), e.ncard ≤ 0) :
    (⊥ : Hypergraph α).Covers G' := by
  intro e he
  have he' := hG' he
  rw [(ncard_eq_zero (hV.subset ((subset_vertexSet_of_mem_edgeSet he').trans sdiff_subset))).1
    (Nat.le_zero.1 (hk e he))] at he'
  exact absurd he' hU.empty_notMem_edgeSet_sdiff

variable [Countable α]

/-- **The cover produced by `m` rounds.** Let `G` satisfy the hardcore condition of Theorem E, let
`U` be an independent set of `G` with `#U ≤ Ψ`, and let `G'` be a hypergraph whose edges are edges
of `∂*_U G` with at most `k` vertices. If `(nextk L)^[m] k = 0`, then `G'` is covered by a
hypergraph on `V(G)` with nonempty edges and `q`-weight at most
`20 * m * (q * δ * #V(G)) + (4 - 4 / 2 ^ k) * (2 * q * δ / p) * Ψ`. -/
theorem exists_cover_of_iterate (hV : V(G).Finite) (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hpq : (p : ℝ) = 32 * q) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) {L : ℕ} (hL : 3 ≤ L)
    (hLV : V(G).ncard + 1 ≤ 2 ^ L) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    {m k : ℕ} (hm : (nextk L)^[m] k = 0) (hU : G.IsIndep U) {Ψ : ℝ} (hΨ : U.ncard ≤ Ψ)
    (hΨ₀ : 0 ≤ Ψ) (hG' : E(G') ⊆ E(G.sdiff U)) (hk : ∀ e ∈ E(G'), e.ncard ≤ k) :
    ∃ F : Hypergraph α, V(F) ⊆ V(G) ∧ (∀ e ∈ E(F), e.Nonempty) ∧ F.Covers G' ∧
      F.weight q ≤ 20 * m * (q * δ * V(G).ncard) + (4 - 4 / 2 ^ k) * (2 * q * δ / p) * Ψ := by
  have hp : (0 : ℝ) < p := hp₀
  have hδp : 0 ≤ 2 * q * δ / p := by positivity
  induction m generalizing k U Ψ G' with
  | zero =>
    rw [Function.iterate_zero_apply] at hm
    subst hm
    exact ⟨⊥, by simp, by simp, bot_covers_of_ncard_le_zero hV hU hG' hk, by norm_num⟩
  | succ m ih =>
    obtain rfl | hk₁ := Nat.eq_zero_or_pos k
    · exact ⟨⊥, by simp, by simp, bot_covers_of_ncard_le_zero hV hU hG' hk, by norm_num; positivity⟩
    rw [Function.iterate_succ_apply] at hm
    have hκ : 0 ≤ (4 - 4 / 2 ^ nextk L k) * (2 * q * δ / p) :=
      mul_nonneg (sub_nonneg.2 (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))) hδp
    obtain ⟨X, hX, hXw⟩ := exists_round hV hp₀ hp₁ hq₀ hpq hδ₀ hδ (nextk_lt hk₁)
      (six_mul_sub_nextk_le hL hk₁) (pow_sub_nextk_sub_one_le hk₁ hLV) hG2 hhc hU hΨ hG' hk hκ
    have hXU : ((X ∪ U).ncard : ℝ) ≤ Ψ + X.ncard := by
      grw [← hΨ]
      exact_mod_cast (ncard_union_le X U).trans_eq (add_comm _ _)
    obtain ⟨F, hFV, hFne, hFcov, hFw⟩ := ih hm ((isIndep_sdiff_iff hU.subset_vertexSet).1 hX).2
      hXU (by positivity)
      (G' := (refinedFragments (G.sdiff U) G' X).restrict {e | e.ncard ≤ nextk L k})
      (fun _ he ↦ mem_edgeSet_sdiff_of_mem_minimalFragments_sdiff he.1.1) fun _ he ↦ he.2
    have hKV : V((refinedFragments (G.sdiff U) G' X).restrict {e | nextk L k < e.ncard}) ⊆ V(G) :=
      sdiff_subset.trans sdiff_subset
    refine ⟨F ⊔ (refinedFragments (G.sdiff U) G' X).restrict {e | nextk L k < e.ncard},
      union_subset hFV hKV, ?_, ?_, ?_⟩
    · rintro e (he | ⟨-, he⟩)
      · exact hFne e he
      · exact nonempty_of_ncard_ne_zero (by grind)
    · intro e he
      obtain ⟨T, hT, hTe⟩ :=
        refinedFragments_covers (finite_edgeSet (hV.subset sdiff_subset)) hG' X e he
      obtain hTk | hTk := le_or_gt T.ncard (nextk L k)
      · obtain ⟨f, hf, hfT⟩ := hFcov T ⟨hT, hTk⟩
        exact ⟨f, .inl hf, hfT.trans hTe⟩
      · exact ⟨T, .inr ⟨hT, hTk⟩, hTe⟩
    grw [weight_sup_le (finite_edgeSet (hV.subset hFV)) (finite_edgeSet (hV.subset hKV)) hq₀.le,
      hFw]
    have h2k : 2 * (4 / 2 ^ k : ℝ) ≤ 4 / 2 ^ nextk L k := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (nextk_lt hk₁ : nextk L k + 1 ≤ k)
      rw [pow_succ] at this
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h4k : (4 / 2 ^ k : ℝ) ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have h4k' : (0 : ℝ) ≤ 4 / 2 ^ nextk L k := by positivity
    have hκp : (4 - 4 / 2 ^ nextk L k) * (2 * q * δ / p) * (p * V(G).ncard) =
        2 * (4 - 4 / 2 ^ nextk L k) * (q * δ * V(G).ncard) := by
      field_simp
    push_cast
    linear_combination hXw + hκp +
      mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (4 / 2 ^ k : ℝ) - 4 / 2 ^ nextk L k ≤ 0)
        (mul_nonneg hδp hΨ₀) +
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith : 3 * (4 / 2 ^ k : ℝ) - 2 * (4 / 2 ^ nextk L k) - 12 ≤ 0)
        (by positivity : 0 ≤ q * δ * V(G).ncard)

end HypergraphContainers.Sprinkle
