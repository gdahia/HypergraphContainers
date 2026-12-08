/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import HypergraphContainers.Interpolating.Algorithm
import HypergraphContainers.Sprinkle.Iterate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The cover container lemma with logarithmic dependence on the uniformity

This file derives, from the interpolating container lemma (Theorem E) of Campos and Samotij, a
cover container lemma whose fingerprints have `O(q * log #V * log r * #V / δ)` elements and whose
covers have nonempty edges, for hypergraphs on a countable type.

The construction sprinkles: Theorem E supplies a hypergraph `G` on the container whose independent
sets are all reasonably likely to be sampled, and repeated conditioning on an independent sample
shrinks the edges of `G` a fixed fraction at a time until nothing is left. What is set aside along
the way is the cover.

## Main definitions

* `HypergraphContainers.Sprinkle.roundCount n r`: the number of rounds of sprinkling used for a
  hypergraph with `n` vertices and edges of at most `r` vertices.

## Main statements

* `HypergraphContainers.Sprinkle.roundCount_le_mul_log`: for `n, r ≥ 2`, the number of rounds is
  at most `20 * log n * log r`.
* `HypergraphContainers.Sprinkle.exists_fingerprints_containers_cover_of_mul_le`: the container
  lemma with fingerprints bounded in terms of the vertices outside the container, for
  `640 * roundCount n r * q ≤ δ`.
* `HypergraphContainers.Sprinkle.exists_fingerprints_containers_cover`: the container lemma, with
  the number of rounds made explicit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*}

/-- The number of rounds of sprinkling used for a hypergraph with `n` vertices and edges of at most
`r` vertices. -/
noncomputable def roundCount (n r : ℕ) : ℕ :=
  ⌈((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) * Real.log (r + 1)⌉₊ + 1

lemma one_le_roundCount (n r : ℕ) : 1 ≤ roundCount n r := Nat.le_add_left _ _

lemma log_succ_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) : Real.log (n + 1) ≤ 2 * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_rpow (by linarith)]
  exact Real.log_le_log (by positivity) (by norm_num; nlinarith)

/-- **The number of rounds is `O(log n * log r)`.** -/
lemma roundCount_le_mul_log {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    roundCount n r ≤ 20 * Real.log n * Real.log r := by
  have hl2 := Real.log_two_gt_d9
  have ha : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hb : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr)
  have hk : (Nat.log 2 (n + 1) : ℝ) * Real.log 2 ≤ Real.log (n + 1) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ n + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hceil := Nat.ceil_lt_add_one
    (mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n + 1) + 3)) (Real.log_nonneg (by simp) :
      0 ≤ Real.log (r + 1)))
  have hk₀ : (0 : ℝ) ≤ Nat.log 2 (n + 1) := Nat.cast_nonneg _
  have key : Real.log 2 * (roundCount n r : ℝ) ≤ Real.log 2 * (20 * Real.log n * Real.log r) := by
    rw [roundCount, Nat.cast_add, Nat.cast_one]
    push_cast at hceil ⊢
    nlinarith [mul_le_mul_of_nonneg_left (log_succ_le_two_mul_log hr)
        (by linarith : (0 : ℝ) ≤ Nat.log 2 (n + 1) + 3),
      mul_le_mul_of_nonneg_left (hk.trans (log_succ_le_two_mul_log hn))
        (by linarith : (0 : ℝ) ≤ 2 * Real.log r),
      mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℝ) ≤ Real.log r),
      mul_le_mul ha hb (by linarith) (by linarith),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log n)
        (by linarith : (0 : ℝ) ≤ Real.log r)) (by linarith : (0 : ℝ) ≤ 15 * Real.log 2 - 10)]
  exact le_of_mul_le_mul_left key (by linarith)

variable [Countable α]

/-- **The cover produced by the sprinkling.** Applied to the hypergraph `G` supplied by Theorem E,
the sprinkling produces a hypergraph on `V(G)` with nonempty edges covering the edges of `G` with at
most `r` vertices, with `q`-weight at most `20 * m * (q * δ * #V(G))`. -/
private lemma exists_cover_core {G : Hypergraph α} (hV : V(G).Finite) {p : unitInterval}
    {q δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hpq : (p : ℝ) = 32 * q) (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 / 2) {L : ℕ} (hL : 3 ≤ L) (hLV : V(G).ncard + 1 ≤ 2 ^ L) {m r : ℕ}
    (hm : (nextk L)^[m] r = 0) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J}) :
    ∃ F : Hypergraph α, V(F) ⊆ V(G) ∧ (∀ e ∈ E(F), e.Nonempty) ∧
      F.Covers (G.restrict {e | e.ncard ≤ r}) ∧ F.weight q ≤ 20 * m * (q * δ * V(G).ncard) := by
  have hU : G.IsIndep ∅ := ⟨empty_subset _, fun e he he' ↦ by
    simpa [subset_empty_iff.1 he'] using hG2 e he⟩
  obtain ⟨F, hFV, hFne, hFcov, hFw⟩ := exists_cover_of_iterate hV hp₀ hp₁ hq₀ hpq hδ₀ hδ hL hLV
    hG2 hhc hm hU (Ψ := 0) (by simp) le_rfl (G' := G.restrict {e | e.ncard ≤ r})
    (fun e he ↦ ⟨e, he.1, sdiff_empty⟩) fun _ he ↦ he.2
  exact ⟨F, hFV, hFne, hFcov, by simpa using hFw⟩

/-- **The cover container lemma with fingerprints bounded by the vertices outside the container**
(Theorem B.2 of Campos and Cheng), for hypergraphs on a countable type, with the number of rounds
`m = roundCount #V(H) r` explicit. Let `H` be a hypergraph with a finite vertex set whose edges have
at most `r` vertices, and let `0 < q`, `δ < 1 / 2` and `640 * m * q ≤ δ`. There are fingerprints
`S` with at most `32 * q * #C + 640 * m * q * #(V(H) \ C) / δ` elements, where `C` is the container
of `S`, such that `C` carries a hypergraph on `C` with nonempty edges that covers `H[C]` and has
`q`-weight at most `δ * q * #C`. -/
theorem exists_fingerprints_containers_cover_of_mul_le {H : Hypergraph α} (hV : V(H).Finite)
    {r : ℕ} (hH : ∀ e ∈ E(H), e.ncard ≤ r) {q δ : ℝ} (hq₀ : 0 < q)
    (hqδ : 640 * roundCount V(H).ncard r * q ≤ δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        S.ncard ≤ 32 * q * (f S).ncard +
          640 * roundCount V(H).ncard r * q * (V(H) \ f S).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          G.Covers (H.induce (f S)) ∧ G.weight q ≤ δ * q * (f S).ncard := by
  set m := roundCount V(H).ncard r
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast one_le_roundCount _ _
  have hδ₀ : 0 < δ := by nlinarith
  have hδm : δ / (20 * m) ≤ δ / 20 := div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by linarith)
  have hcase : 32 * q ≤ δ / (20 * m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  set p : unitInterval := ⟨32 * q, by positivity, by linarith⟩
  have hp₀ : 0 < p := unitInterval.coe_pos.1 (by simp [p, hq₀])
  have hp₁ : p < 1 := unitInterval.coe_lt_one.1 (by simp only [p]; linarith)
  obtain ⟨𝒮, g, f, hg, hf⟩ := HypergraphContainers.Interpolating.exists_fingerprints_containers
    hV hp₀ hcase (by linarith)
  refine ⟨𝒮, g, f, hg, ?_⟩
  intro S hS
  obtain ⟨hSV, hfSV, hcard, G, hGV, hG2, hGcov, hhc⟩ := hf S hS
  refine ⟨hSV, hfSV, ?_, ?_⟩
  · have : δ / (20 * m) * S.ncard ≤
        32 * q * ((V(H) \ f S).ncard + δ / (20 * m) * (f S).ncard) := hcard
    rw [← sub_le_iff_le_add', le_div_iff₀ hδ₀]
    field_simp at this
    linarith
  have hGf : V(G) ⊆ f S := hGV ▸ sdiff_subset
  obtain ⟨F, hFV, hFne, hFcov, hFw⟩ := exists_cover_core (hV.subset (hGf.trans hfSV)) hp₀ hp₁
    hq₀ rfl (by positivity) (by linarith) (L := Nat.log 2 (V(H).ncard + 1) + 3) (m := m)
    (by omega)
    ((Nat.add_le_add_right (ncard_le_ncard (hGf.trans hfSV) hV) 1).trans
      (Nat.lt_pow_succ_log_self (by norm_num) _).le |>.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (iterate_nextk_eq_zero (by omega) r) hG2 hhc
  refine ⟨⟨f S, E(F), fun e he ↦ (subset_vertexSet_of_mem_edgeSet he).trans (hFV.trans hGf)⟩,
    rfl, hFne, ?_, ?_⟩
  · refine hFcov.trans fun e ⟨he, heS⟩ ↦ ?_
    obtain ⟨e', he', he'e⟩ := hGcov e ⟨he, heS⟩
    exact ⟨e', ⟨he', (ncard_le_ncard he'e (hV.subset (subset_vertexSet_of_mem_edgeSet he))).trans
      (hH e he)⟩, he'e⟩
  · grw [weight, ← ncard_le_ncard hGf (hV.subset hfSV)]
    refine hFw.trans_eq ?_
    field_simp

/-- **The cover container lemma with logarithmic dependence on the uniformity**, for hypergraphs on
a countable type, with the number of rounds `m = roundCount #V(H) r` explicit. Let `H` be a
hypergraph with a finite vertex set whose edges have at most `r` vertices, and let
`0 < q < δ < 1 / 2`. There are fingerprints with at most `640 * m * q * #V(H) / δ` elements whose
containers `C` carry a hypergraph on `C` with nonempty edges that covers `H[C]` and has `q`-weight
at most `δ * q * #C`. -/
theorem exists_fingerprints_containers_cover {H : Hypergraph α} (hV : V(H).Finite) {r : ℕ}
    (hH : ∀ e ∈ E(H), e.ncard ≤ r) {q δ : ℝ} (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        S.ncard ≤ 640 * roundCount V(H).ncard r * q * V(H).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          G.Covers (H.induce (f S)) ∧ G.weight q ≤ δ * q * (f S).ncard := by
  set m := roundCount V(H).ncard r
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast one_le_roundCount _ _
  have hδ₀ : 0 < δ := hq₀.trans hqδ
  by_cases hcase : 640 * m * q ≤ δ
  · obtain ⟨𝒮, g, f, hg, hf⟩ := exists_fingerprints_containers_cover_of_mul_le hV hH hq₀ hcase hδ
    refine ⟨𝒮, g, f, hg, ?_⟩
    intro S hS
    obtain ⟨hSV, hfSV, hcard, hG⟩ := hf S hS
    refine ⟨hSV, hfSV, ?_, hG⟩
    have hn : ((V(H) \ f S).ncard : ℝ) + (f S).ncard = V(H).ncard := by
      exact_mod_cast ncard_sdiff_add_ncard_of_subset hfSV hV
    grw [hcard]
    rw [le_div_iff₀ hδ₀, add_mul, div_mul_cancel₀ _ hδ₀.ne', ← hn]
    nlinarith [(by positivity : (0 : ℝ) ≤ q * (f S).ncard)]
  · push Not at hcase
    refine ⟨H.indepSets, id, id, fun I hI ↦ ⟨hI, subset_rfl, subset_rfl⟩, ?_⟩
    intro S hS
    refine ⟨IsIndep.subset_vertexSet hS, IsIndep.subset_vertexSet hS, ?_, ⟨S, ∅, by simp⟩, rfl,
      by simp, fun e ⟨he, heS⟩ ↦ absurd heS (IsIndep.not_subset hS he), ?_⟩
    swap
    · simpa [weight] using mul_nonneg (mul_nonneg hδ₀.le hq₀.le) (Nat.cast_nonneg S.ncard)
    rw [le_div_iff₀ hδ₀]
    grw [ncard_le_ncard (IsIndep.subset_vertexSet hS) hV]
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ V(H).ncard)]

end HypergraphContainers.Sprinkle
