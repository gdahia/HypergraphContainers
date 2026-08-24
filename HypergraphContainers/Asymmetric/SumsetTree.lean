/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Sumset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The container tree for sets with small product set

Iterating `AsymmetricContainers.node_step` builds a tree of containers.  This file bounds the
number of its leaves by `M ^ u`, where `M` bounds the number of children of a node and `u` bounds
the depth, measured by the potential `AsymmetricContainers.pot`.

## Main definitions

* `AsymmetricContainers.wshrink` : the number of times a class of a given size can still be
  multiplied by `1 - δ`.
* `AsymmetricContainers.w3` : the number of times the last class can still lose `δ q` vertices.
* `AsymmetricContainers.pot` : the potential of a node.
-/

open Finset
open scoped Pointwise

namespace AsymmetricContainers

/-- The number of times a class of size `x` can still shrink by a factor `1 - δ`. -/
noncomputable def wshrink (δ : ℝ) (x : ℕ) : ℕ :=
  if x = 0 then 0 else ⌈Real.log x / (-Real.log (1 - δ))⌉₊ + 1

/-- The number of times the last class can still lose `δ q` vertices, when `y` of them have
already been lost and at most `m` may be lost in total. -/
noncomputable def w3 (δ : ℝ) (q m y : ℕ) : ℕ := ⌈((m : ℝ) + 1 - y) / (δ * q)⌉₊

section Potential

variable {δ : ℝ}

lemma log_one_sub_pos (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) : 0 < -Real.log (1 - δ) := by
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  have h2 : (1 : ℝ) - δ < 1 := by linarith
  have := Real.log_neg h1 h2
  linarith

lemma wshrink_mono (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {x y : ℕ} (h : x ≤ y) :
    wshrink δ x ≤ wshrink δ y := by
  unfold wshrink
  split_ifs with hx hy hy
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · have hL := log_one_sub_pos hδ0 hδ1
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hx
    have hxy : (x : ℝ) ≤ y := by exact_mod_cast h
    have hlog : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
    exact Nat.add_le_add_right
      (Nat.ceil_mono (div_le_div_of_nonneg_right hlog hL.le)) 1

lemma ceil_sub_one_lt {a : ℝ} (ha : 0 < a) : ⌈a - 1⌉₊ < ⌈a⌉₊ := by
  have h1 : (1 : ℕ) ≤ ⌈a⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast ha)
  have h2 : ⌈a - 1⌉₊ ≤ ⌈a⌉₊ - 1 := by
    rw [Nat.ceil_le, Nat.cast_sub h1, Nat.cast_one]
    have := Nat.le_ceil a
    linarith
  omega

lemma wshrink_lt (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {x y : ℕ} (hx : 1 ≤ x)
    (h : (y : ℝ) ≤ (1 - δ) * x) : wshrink δ y < wshrink δ x := by
  have hL := log_one_sub_pos hδ0 hδ1
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hxne : ¬ (x = 0) := by omega
  unfold wshrink
  rw [if_neg hxne]
  split_ifs with hy
  · omega
  · have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hy
    have h1 : (0 : ℝ) < 1 - δ := by linarith
    have h2 : Real.log y ≤ Real.log (1 - δ) + Real.log x := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) h
    have hdiv : Real.log y / (-Real.log (1 - δ))
        ≤ Real.log x / (-Real.log (1 - δ)) - 1 := by
      have heq : Real.log x / (-Real.log (1 - δ)) - 1
          = (Real.log x - -Real.log (1 - δ)) / (-Real.log (1 - δ)) := by
        rw [sub_div, div_self (ne_of_gt hL)]
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hL.le
    have hly : (0 : ℝ) ≤ Real.log y := Real.log_nonneg hy1
    have hyq : (0 : ℝ) ≤ Real.log y / (-Real.log (1 - δ)) := by positivity
    have hone : (0 : ℝ) < Real.log x / (-Real.log (1 - δ)) := by linarith
    have hlt := ceil_sub_one_lt hone
    have hmono := Nat.ceil_mono hdiv
    omega

lemma w3_mono {q m y y' : ℕ} (hδ0 : 0 < δ) (hq : 0 < q) (h : y ≤ y') :
    w3 δ q m y' ≤ w3 δ q m y := by
  have hqpos : (0 : ℝ) < δ * q := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hyy : (y : ℝ) ≤ y' := by exact_mod_cast h
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hqpos.le)

lemma w3_lt {q m y y' : ℕ} (hδ0 : 0 < δ) (hq : 0 < q) (hy : y ≤ m)
    (h : (y : ℝ) + δ * q ≤ y') : w3 δ q m y' < w3 δ q m y := by
  have hqpos : (0 : ℝ) < δ * q := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hym : (y : ℝ) ≤ m := by exact_mod_cast hy
  have hApos : (0 : ℝ) < ((m : ℝ) + 1 - y) / (δ * q) := by
    apply div_pos _ hqpos
    linarith
  have hstep : ((m : ℝ) + 1 - y') / (δ * q) ≤ ((m : ℝ) + 1 - y) / (δ * q) - 1 := by
    have heq : ((m : ℝ) + 1 - y) / (δ * q) - 1 = ((m : ℝ) + 1 - y - δ * q) / (δ * q) := by
      rw [eq_div_iff (ne_of_gt hqpos), sub_mul, div_mul_cancel₀ _ (ne_of_gt hqpos), one_mul]
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hqpos.le
  have hlt := ceil_sub_one_lt hApos
  have hmono := Nat.ceil_mono hstep
  unfold w3
  omega

end Potential

/-! ### The container tree -/

variable {G : Type*} [DecidableEq G] [Group G]

/-- The potential of a node of the container tree: the number of shrinking steps still available
in each of the three classes. -/
noncomputable def pot (δ : ℝ) (q m : ℕ) (F V₁ V₂ V₃ : Finset G) : ℕ :=
  wshrink δ V₁.card + wshrink δ V₂.card + w3 δ q m (F \ V₃).card

lemma shrinkConst_pos {n r₀ : ℕ} {R : ℝ} (hR : 0 < R) : 0 < shrinkConst n r₀ R := by
  rw [shrinkConst]
  refine lt_min (by norm_num) ?_
  positivity

lemma shrinkConst_le_half {n r₀ : ℕ} {R : ℝ} : shrinkConst n r₀ R ≤ 1 / 2 := min_le_left _ _

lemma leaf_count {F₁ F₂ V₁ V₂ V₃ : Finset G} (h1 : V₁ ⊆ F₁) (h2 : V₂ ⊆ F₂) :
    ((V₁ ×ˢ V₂).filter fun p => p.1 * p.2 ∉ (F₁ * F₂) \ V₃).card
      = (phyp V₁ V₂ V₃).card := by
  classical
  rw [card_phyp, ppairs]
  refine congrArg Finset.card (Finset.filter_congr fun p hp => ?_)
  rw [Finset.mem_product] at hp
  have hmem : p.1 * p.2 ∈ F₁ * F₂ := Finset.mul_mem_mul (h1 hp.1) (h2 hp.2)
  rw [mem_sdiff]
  constructor
  · intro hcon
    by_contra hV
    exact hcon ⟨hmem, hV⟩
  · intro hV hcon
    exact hcon.2 hV

/-- **The container tree.**  A node of potential at most `u` needs at most `M ^ u` containers,
where `M` bounds the number of children of a node. -/
theorem tree_bound {F₁ F₂ : Finset G} {R ε : ℝ} {b q m s₁ s₂ N : ℕ}
    (hR : 0 < R) (hRε : R * ε ^ 2 = 1)
    (hq1 : 1 ≤ q) (hqm : q ≤ m) (hb1 : 1 ≤ b) (hbq : q ≤ b * b) (hbm : b ≤ m)
    (hbs1 : b ≤ s₁) (hs12 : s₁ ≤ s₂)
    (hN1 : F₁.card ≤ N) (hN2 : F₂.card ≤ N) (hN3 : (F₁ * F₂).card ≤ N) :
    ∀ (u : ℕ) (V₁ V₂ V₃ : Finset G), V₁ ⊆ F₁ → V₂ ⊆ F₂ → V₃ ⊆ F₁ * F₂ →
      pot (shrinkConst 2 1 R) q m (F₁ * F₂) V₁ V₂ V₃ ≤ u →
      ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
        𝒜.card ≤ (((b + 1) * (N + 1) ^ b) ^ 3) ^ u ∧
        (∀ A ∈ 𝒜, A.1 ⊆ V₁ ∧ A.2.1 ⊆ V₂ ∧ (F₁ * F₂) \ V₃ ⊆ A.2.2 ∧ A.2.2 ⊆ F₁ * F₂ ∧
          (max A.1.card A.2.1.card < q ∨
            ((((A.1 ×ˢ A.2.1).filter fun p => p.1 * p.2 ∉ A.2.2).card : ℝ)
              ≤ ε ^ 2 * A.1.card * A.2.1.card))) ∧
        (∀ X₁ ⊆ V₁, ∀ X₂ ⊆ V₂, X₁.card = s₁ → X₂.card = s₂ → (X₁ * X₂).card ≤ m →
          (F₁ * F₂) \ V₃ ⊆ X₁ * X₂ →
          ∃ A ∈ 𝒜, X₁ ⊆ A.1 ∧ X₂ ⊆ A.2.1 ∧ A.2.2 ⊆ X₁ * X₂) := by
  classical
  set δ := shrinkConst 2 1 R with hδdef
  set F := F₁ * F₂ with hFdef
  set M := ((b + 1) * (N + 1) ^ b) ^ 3 with hMdef
  have hδ0 : 0 < δ := shrinkConst_pos hR
  have hδ1 : δ ≤ 1 / 2 := shrinkConst_le_half
  have hs1pos : 1 ≤ s₁ := le_trans hb1 hbs1
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by positivity)
  intro u
  induction u with
  | zero =>
      intro V₁ V₂ V₃ _ _ _ hpot
      refine ⟨∅, by simp, by simp, ?_⟩
      intro X₁ hX1 X₂ _ hc1 _ _ _
      exfalso
      have hV1 : V₁.card = 0 := by
        by_contra hne
        have h1 : 1 ≤ wshrink δ V₁.card := by
          unfold wshrink
          rw [if_neg hne]
          omega
        unfold pot at hpot
        omega
      have h2 : X₁.card ≤ V₁.card := card_le_card hX1
      omega
  | succ u ih =>
      intro V₁ V₂ V₃ h1 h2 h3 hpot
      by_cases hprune : s₁ ≤ V₁.card ∧ s₂ ≤ V₂.card ∧ (F \ V₃).card ≤ m
      case neg =>
        refine ⟨∅, by simp, by simp, ?_⟩
        intro X₁ hX1 X₂ hX2 hc1 hc2 hmX hFV
        exact absurd ⟨hc1 ▸ card_le_card hX1, hc2 ▸ card_le_card hX2,
          le_trans (card_le_card hFV) hmX⟩ hprune
      obtain ⟨hs1V, hs2V, hFVm⟩ := hprune
      by_cases hleaf : max V₁.card V₂.card < q ∨
          ((phyp V₁ V₂ V₃).card : ℝ) < ε ^ 2 * V₁.card * V₂.card
      case pos =>
        refine ⟨{(V₁, V₂, F \ V₃)}, ?_, ?_, ?_⟩
        · rw [card_singleton]
          exact Nat.one_le_pow _ _ (by omega)
        · intro A hA
          rw [mem_singleton] at hA
          subst hA
          refine ⟨subset_rfl, subset_rfl, subset_rfl, sdiff_subset, ?_⟩
          rcases hleaf with hl | hl
          · exact Or.inl hl
          · refine Or.inr ?_
            rw [leaf_count h1 h2]
            linarith
        · intro X₁ hX1 X₂ hX2 _ _ _ hFV
          exact ⟨_, mem_singleton_self _, hX1, hX2, hFV⟩
      push_neg at hleaf
      obtain ⟨hqle, hEle⟩ := hleaf
      have hbV1 : b ≤ V₁.card := le_trans hbs1 hs1V
      have hbV2 : b ≤ V₂.card := le_trans (le_trans hbs1 hs12) hs2V
      obtain ⟨𝒞, hCcard, hCprop, hCcover⟩ :=
        node_step hR hRε hEle hqle hq1 hqm hb1 hbV1 hbV2 hbq hbm
      have hchild : ∀ c ∈ 𝒞, ∃ 𝒜' : Finset (Finset G × Finset G × Finset G),
          𝒜'.card ≤ M ^ u ∧
          (∀ A ∈ 𝒜', A.1 ⊆ c.1 ∧ A.2.1 ⊆ c.2.1 ∧ F \ c.2.2 ⊆ A.2.2 ∧ A.2.2 ⊆ F ∧
            (max A.1.card A.2.1.card < q ∨
              ((((A.1 ×ˢ A.2.1).filter fun p => p.1 * p.2 ∉ A.2.2).card : ℝ)
                ≤ ε ^ 2 * A.1.card * A.2.1.card))) ∧
          (∀ X₁ ⊆ c.1, ∀ X₂ ⊆ c.2.1, X₁.card = s₁ → X₂.card = s₂ → (X₁ * X₂).card ≤ m →
            F \ c.2.2 ⊆ X₁ * X₂ →
            ∃ A ∈ 𝒜', X₁ ⊆ A.1 ∧ X₂ ⊆ A.2.1 ∧ A.2.2 ⊆ X₁ * X₂) := by
        intro c hc
        obtain ⟨hc1, hc2, hc3, hshr⟩ := hCprop c hc
        refine ih c.1 c.2.1 c.2.2 (hc1.trans h1) (hc2.trans h2) (hc3.trans h3) ?_
        have hmono1 : wshrink δ c.1.card ≤ wshrink δ V₁.card :=
          wshrink_mono hδ0 hδ1 (card_le_card hc1)
        have hmono2 : wshrink δ c.2.1.card ≤ wshrink δ V₂.card :=
          wshrink_mono hδ0 hδ1 (card_le_card hc2)
        have hmono3 : w3 δ q m (F \ c.2.2).card ≤ w3 δ q m (F \ V₃).card :=
          w3_mono hδ0 hq1 (card_le_card (sdiff_subset_sdiff subset_rfl hc3))
        have hV1pos : 1 ≤ V₁.card := le_trans hs1pos hs1V
        have hV2pos : 1 ≤ V₂.card := le_trans (le_trans hs1pos hs12) hs2V
        unfold pot at hpot ⊢
        rcases hshr with hs | hs | hs
        · have hlt := wshrink_lt hδ0 hδ1 hV1pos hs
          omega
        · have hlt := wshrink_lt hδ0 hδ1 hV2pos hs
          omega
        · have e1 : (F \ V₃).card + V₃.card = F.card :=
            Finset.card_sdiff_add_card_eq_card h3
          have e2 : (F \ c.2.2).card + c.2.2.card = F.card :=
            Finset.card_sdiff_add_card_eq_card (hc3.trans h3)
          have hcard3 : ((F \ V₃).card : ℝ) + δ * q ≤ ((F \ c.2.2).card : ℝ) := by
            have e1' : ((F \ V₃).card : ℝ) + V₃.card = F.card := by exact_mod_cast e1
            have e2' : ((F \ c.2.2).card : ℝ) + c.2.2.card = F.card := by exact_mod_cast e2
            linarith
          have hlt := w3_lt hδ0 hq1 hFVm hcard3
          omega
      choose! 𝒜f hf1 hf2 hf3 using hchild
      refine ⟨𝒞.biUnion 𝒜f, ?_, ?_, ?_⟩
      · refine le_trans card_biUnion_le ?_
        have hsum : ∑ c ∈ 𝒞, (𝒜f c).card ≤ 𝒞.card * M ^ u := by
          calc ∑ c ∈ 𝒞, (𝒜f c).card ≤ ∑ _c ∈ 𝒞, M ^ u := Finset.sum_le_sum fun c hc => hf1 c hc
            _ = 𝒞.card * M ^ u := by rw [Finset.sum_const, smul_eq_mul]
        have hCM : 𝒞.card ≤ M := by
          refine le_trans hCcard ?_
          have hMeq : M = ((b + 1) * (N + 1) ^ b) *
              (((b + 1) * (N + 1) ^ b) * ((b + 1) * (N + 1) ^ b)) := by
            rw [hMdef]; ring
          rw [hMeq]
          refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_) <;>
            refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) b)
          · exact le_trans (card_le_card h1) hN1
          · exact le_trans (card_le_card h2) hN2
          · exact le_trans (card_le_card h3) hN3
        calc ∑ c ∈ 𝒞, (𝒜f c).card ≤ 𝒞.card * M ^ u := hsum
          _ ≤ M * M ^ u := Nat.mul_le_mul_right _ hCM
          _ = M ^ (u + 1) := by rw [pow_succ, mul_comm]
      · intro A hA
        obtain ⟨c, hc, hA'⟩ := mem_biUnion.1 hA
        obtain ⟨hc1, hc2, hc3, -⟩ := hCprop c hc
        obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := hf2 c hc A hA'
        exact ⟨hA1.trans hc1, hA2.trans hc2,
          le_trans (sdiff_subset_sdiff subset_rfl hc3) hA3, hA4, hA5⟩
      · intro X₁ hX1 X₂ hX2 hcx1 hcx2 hmX hFV
        obtain ⟨c, hc, hcX1, hcX2, hcX3⟩ := hCcover X₁ hX1 X₂ hX2 hmX
        have hFc : F \ c.2.2 ⊆ X₁ * X₂ := by
          intro v hv
          rw [mem_sdiff] at hv
          by_cases hV3 : v ∈ V₃
          · by_contra hcon
            exact hv.2 (hcX3 (mem_sdiff.2 ⟨hV3, hcon⟩))
          · exact hFV (mem_sdiff.2 ⟨hv.1, hV3⟩)
        obtain ⟨A, hA, hA1, hA2, hA3⟩ := hf3 c hc X₁ hcX1 X₂ hcX2 hcx1 hcx2 hmX hFc
        exact ⟨A, mem_biUnion.2 ⟨c, hc, hA⟩, hA1, hA2, hA3⟩

end AsymmetricContainers
