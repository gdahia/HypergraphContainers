/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Sprinkle.Round

/-!
# Iterating the rounds

Repeating `HypergraphContainers.Sprinkle.exists_round` shrinks the surviving edges until none is
left, and the edges discarded along the way form a cover of small `q`-weight.

The bound on the number of surviving vertices decreases according to `nextk L k = k - 1 - (k-1)/L`,
which removes a `1/L` fraction of `k` at each round while always removing at least one vertex, so
that `O(L log k)` rounds suffice.

## Main results

* `exists_cover_of_iterate` : the cover produced by `m` rounds, with `q`-weight at most
  `20 m q δ |C|` when the process starts from the empty sample.
-/

@[expose] public section

open Finset

namespace HypergraphContainers.Sprinkle

open HypergraphContainers

variable {α : Type*} [DecidableEq α] {p q δ : ℝ} {C U X : Finset α} {𝓖 𝓖' : Finset (Finset α)}

/-- The bound on the number of vertices of a surviving edge after one round. -/
def nextk (L k : ℕ) : ℕ := k - 1 - (k - 1) / L

lemma nextk_lt {L k : ℕ} (hk : 1 ≤ k) : nextk L k < k := by
  unfold nextk
  calc k - 1 - (k - 1) / L ≤ k - 1 := Nat.sub_le _ _
    _ < k := by omega

lemma nextk_zero (L : ℕ) : nextk L 0 = 0 := by simp [nextk]

/-- The number of vertices removed in one round. -/
lemma sub_nextk {L k : ℕ} (hk : 1 ≤ k) : k - nextk L k = 1 + (k - 1) / L := by
  have h : (k - 1) / L ≤ k - 1 := Nat.div_le_self _ _
  obtain ⟨j, hj⟩ : ∃ j, (k - 1) / L = j := ⟨_, rfl⟩
  unfold nextk
  rw [hj] at h ⊢
  omega

/-! ### One round, structurally -/

/-- The edges kept by a round have at least one and at most `k` vertices and lie in `C`. -/
lemma mem_kept {k' : ℕ} (h𝓚C : ∀ E ∈ sdiffEdges U 𝓖, E ⊆ C)
    {F : Finset α} (hF : F ∈ {F ∈ refn X (sdiffEdges U 𝓖) 𝓖' | k' < F.card}) :
    F ⊆ C ∧ F.Nonempty := by
  obtain ⟨hFr, hFk⟩ := Finset.mem_filter.1 hF
  exact ⟨nextK_subset_ground h𝓚C (refn_subset hFr), Finset.card_pos.1 (by omega)⟩

/-- Every edge of `𝓖'` contains one of the edges produced by a round. -/
lemma exists_refn_subset (h𝓖'sub : 𝓖' ⊆ sdiffEdges U 𝓖) {E : Finset α} (hE : E ∈ 𝓖') :
    ∃ F ∈ refn X (sdiffEdges U 𝓖) 𝓖', F ⊆ E := by
  classical
  set 𝓚 := sdiffEdges U 𝓖 with h𝓚
  obtain ⟨F', hF', hF'E⟩ :=
    exists_mem_minl_subset (𝓐 := sdiffEdges X 𝓖') (mem_sdiffEdges.2 ⟨E, hE, rfl⟩)
  obtain ⟨E'', hE'', hE''X⟩ := mem_sdiffEdges.1 (minl_subset hF')
  have hF'K : F' ∈ sdiffEdges X 𝓚 := mem_sdiffEdges.2 ⟨E'', h𝓖'sub hE'', hE''X⟩
  obtain ⟨F, hF, hFF'⟩ := exists_mem_minl_subset hF'K
  exact ⟨F, mem_refn.2 ⟨hF, F', hF', hFF'⟩, hFF'.trans (hF'E.trans Finset.sdiff_subset)⟩

/-- The edges of `𝓖'` reduced below `k'` vertices are surviving edges of the enlarged sample. -/
lemma small_subset_sdiffEdges {k' : ℕ} :
    {F ∈ refn X (sdiffEdges U 𝓖) 𝓖' | F.card ≤ k'} ⊆ sdiffEdges (U ∪ X) 𝓖 := by
  intro F hF
  have := minl_subset (refn_subset (Finset.mem_filter.1 hF).1)
  rwa [sdiffEdges_sdiffEdges] at this

/-! ### The iteration -/

/-- **The cover produced by `m` rounds.** If the size bound `k` reaches `0` after `m` applications
of `nextk L₀`, then the surviving edges of `𝓖'` can be covered by a family of `q`-weight at most
`20 m q δ |C|` plus a term proportional to the number of vertices sampled so far. -/
theorem exists_cover_of_iterate (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hpq : p = 32 * q)
    (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) {L₀ : ℕ} (hL₀ : 3 ≤ L₀) (hL₀C : C.card + 1 ≤ 2 ^ L₀)
    (h𝓖C : ∀ E ∈ 𝓖, E ⊆ C) (h𝓖2 : ∀ E ∈ 𝓖, 2 ≤ E.card)
    (hhc : ∀ L ∈ indep C 𝓖, (1 - δ) ^ L.card * p ^ L.card * prob p C (indep C 𝓖)
            ≤ prob p C {J ∈ indep C 𝓖 | L ⊆ J}) :
    ∀ (m k : ℕ), (nextk L₀)^[m] k = 0 →
      ∀ (U : Finset α) (Ψ : ℝ), U ∈ indep C 𝓖 → (U.card : ℝ) ≤ Ψ → 0 ≤ Ψ →
      ∀ 𝓖' : Finset (Finset α), 𝓖' ⊆ sdiffEdges U 𝓖 → (∀ E ∈ 𝓖', E.card ≤ k) →
      ∃ ℱ : Finset (Finset α), (∀ E ∈ ℱ, E ⊆ C ∧ E.Nonempty) ∧
        (∀ E ∈ 𝓖', ∃ F ∈ ℱ, F ⊆ E) ∧
        wt q ℱ ≤ 20 * m * (q * δ * C.card) + (4 - 4 / 2 ^ k) * (2 * q * δ / p) * Ψ := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk U Ψ hU hΨ hΨ0 𝓖' h𝓖'sub h𝓖'k
    simp only [Function.iterate_zero, id_eq] at hk
    subst hk
    have h𝓖'empty : 𝓖' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro E hE
      have : E = ∅ := Finset.card_eq_zero.1 (by have := h𝓖'k E hE; omega)
      exact empty_notMem_sdiffEdges hU (this ▸ h𝓖'sub hE)
    refine ⟨∅, by simp, by simp [h𝓖'empty], ?_⟩
    simp
  | succ m ih =>
    intro k hk U Ψ hU hΨ hΨ0 𝓖' h𝓖'sub h𝓖'k
    rw [Function.iterate_succ_apply] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h𝓖'empty : 𝓖' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro E hE
        have : E = ∅ := Finset.card_eq_zero.1 (by have := h𝓖'k E hE; omega)
        exact empty_notMem_sdiffEdges hU (this ▸ h𝓖'sub hE)
      refine ⟨∅, by simp, by simp [h𝓖'empty], ?_⟩
      have hz : (4 : ℝ) - 4 / 2 ^ (0 : ℕ) = 0 := by norm_num
      rw [wt_empty, hz, zero_mul, zero_mul, add_zero]
      positivity
    -- the size bound decreases
    set k' := nextk L₀ k with hk'
    have hkk' : k' < k := nextk_lt hk1
    have hd : k - k' = 1 + (k - 1) / L₀ := sub_nextk hk1
    have hd6 : 6 * (k - k') ≤ 3 * k + 3 := by
      have h3 : 3 * ((k - 1) / L₀) ≤ k - 1 := by
        calc 3 * ((k - 1) / L₀) ≤ L₀ * ((k - 1) / L₀) := Nat.mul_le_mul_right _ hL₀
          _ ≤ k - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
      omega
    have hnk : (C.card + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1) := by
      have hexp : L₀ * ((k - 1) / L₀) ≤ k - 1 := by
        rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have hd1 : k - k' - 1 = (k - 1) / L₀ := by
        obtain ⟨j, hj⟩ : ∃ j, (k - 1) / L₀ = j := ⟨_, rfl⟩
        rw [hj] at hd ⊢
        omega
      calc (C.card + 1) ^ (k - k' - 1) ≤ (2 ^ L₀) ^ (k - k' - 1) :=
            Nat.pow_le_pow_left hL₀C _
        _ = 2 ^ (L₀ * ((k - 1) / L₀)) := by rw [← pow_mul, hd1]
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hexp
    -- carry out the round
    set κ : ℝ := (4 - 4 / 2 ^ k') * (2 * q * δ / p) with hκdef
    have hκ0 : 0 ≤ κ := by
      have h1 : (0 : ℝ) < 2 ^ k' := by positivity
      have hone : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
      have h2 : (4 : ℝ) / 2 ^ k' ≤ 4 := div_le_self (by norm_num) hone
      have : (0 : ℝ) ≤ 2 * q * δ / p := by positivity
      nlinarith
    obtain ⟨X, hX, hXbound⟩ := exists_round hp₀ hp₁ hq₀ hpq hδ₀ hδ hkk' hd6 hnk h𝓖C h𝓖2 hhc
      hU hΨ h𝓖'sub h𝓖'k hκ0
    have hUC : U ⊆ C := (mem_indep.1 hU).1
    have hXU : X ∪ U ∈ indep C 𝓖 := ((mem_indep_sdiffEdges hUC).1 hX).2
    have hUX : U ∪ X ∈ indep C 𝓖 := by rwa [Finset.union_comm] at hXU
    -- recurse on the edges that were reduced below `k'`
    have hcardUX : (((U ∪ X).card : ℝ)) ≤ Ψ + X.card := by
      have h1 := Finset.card_union_le U X
      have h2 : (((U ∪ X).card : ℝ)) ≤ (U.card : ℝ) + (X.card : ℝ) := by exact_mod_cast h1
      linarith
    obtain ⟨ℱ₂, hℱ₂mem, hℱ₂cov, hℱ₂wt⟩ := ih k' hk (U ∪ X) (Ψ + X.card) hUX hcardUX
      (by positivity) {F ∈ refn X (sdiffEdges U 𝓖) 𝓖' | F.card ≤ k'} small_subset_sdiffEdges
      (fun E hE ↦ (Finset.mem_filter.1 hE).2)
    refine ⟨{F ∈ refn X (sdiffEdges U 𝓖) 𝓖' | k' < F.card} ∪ ℱ₂, ?_, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_union.1 hE with h | h
      · exact mem_kept (fun E hE ↦ subset_of_mem_sdiffEdges h𝓖C hE) h
      · exact hℱ₂mem E h
    · intro E hE
      obtain ⟨F, hF, hFE⟩ := exists_refn_subset h𝓖'sub hE
      rcases lt_or_ge k' F.card with h | h
      · exact ⟨F, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hF, h⟩), hFE⟩
      · obtain ⟨F', hF', hF'F⟩ := hℱ₂cov F (Finset.mem_filter.2 ⟨hF, h⟩)
        exact ⟨F', Finset.mem_union_right _ hF', hF'F.trans hFE⟩
    · -- the weight bookkeeping
      have hunion := wt_union_le (p := q) hq₀.le
        {F ∈ refn X (sdiffEdges U 𝓖) 𝓖' | k' < F.card} ℱ₂
      have hc : (0 : ℝ) < 2 ^ k := by positivity
      have hc' : (0 : ℝ) < 2 ^ k' := by positivity
      have hcoef : (4 : ℝ) / 2 ^ k + (4 - 4 / 2 ^ k') ≤ 4 - 4 / 2 ^ k := by
        have hk2 : (2 : ℝ) * 2 ^ k' ≤ 2 ^ k := by
          have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show k' + 1 ≤ k by omega)
          rwa [pow_succ, mul_comm] at h
        have h8 : (8 : ℝ) / 2 ^ k ≤ 4 / 2 ^ k' := by
          rw [div_le_iff₀ hc, show (4 : ℝ) / 2 ^ k' * 2 ^ k = 4 * 2 ^ k / 2 ^ k' by ring,
            le_div_iff₀ hc']
          linarith
        have h4 : (4 : ℝ) / 2 ^ k + 4 / 2 ^ k = 8 / 2 ^ k := by ring
        linarith
      have hcst : (4 : ℝ) / 2 ^ k ≤ 4 :=
        div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      have hα : (4 : ℝ) - 4 / 2 ^ k' ≤ 4 := by
        have : (0 : ℝ) < 4 / 2 ^ k' := by positivity
        linarith
      have hpq' : (0 : ℝ) < p := hp₀
      have hkey : 4 / 2 ^ k * (q * (3 * δ * C.card + 2 * δ / p * Ψ)) + κ * (p * C.card)
            + (20 * (m : ℝ) * (q * δ * C.card) + (4 - 4 / 2 ^ k') * (2 * q * δ / p) * (Ψ + X.card))
            - κ * X.card
          ≤ 20 * ((m : ℝ) + 1) * (q * δ * C.card) + (4 - 4 / 2 ^ k) * (2 * q * δ / p) * Ψ := by
        have hexp1 : κ * (p * C.card) = (4 - 4 / 2 ^ k') * (2 * q * δ * C.card) := by
          rw [hκdef]; field_simp
        have hexp2 : 4 / 2 ^ k * (q * (3 * δ * C.card + 2 * δ / p * Ψ))
            = 3 * (4 / 2 ^ k) * (q * δ * C.card) + (4 / 2 ^ k) * (2 * q * δ / p) * Ψ := by
          field_simp
        have hcancel : κ * (X.card : ℝ) = (4 - 4 / 2 ^ k') * (2 * q * δ / p) * (X.card : ℝ) := by
          rw [hκdef]
        rw [hexp1, hexp2, hcancel]
        have hqδC : (0 : ℝ) ≤ q * δ * C.card := by positivity
        have hΨcoef : (0 : ℝ) ≤ 2 * q * δ / p := by positivity
        have hBΨ : (0 : ℝ) ≤ 2 * q * δ / p * Ψ := mul_nonneg hΨcoef hΨ0
        linarith [mul_nonneg (sub_nonneg.2 hcoef) hBΨ,
          mul_nonneg (sub_nonneg.2 hcst) hqδC, mul_nonneg (sub_nonneg.2 hα) hqδC]
      push_cast
      linarith [hunion, hXbound, hℱ₂wt, hkey]

end HypergraphContainers.Sprinkle
