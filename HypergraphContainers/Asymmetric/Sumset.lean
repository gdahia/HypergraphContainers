/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Main
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases

/-!
# The product-set hypergraph

For subsets `V₁, V₂, V₃` of a group `G`, the *product-set hypergraph* is the tripartite
hypergraph whose edges are the triples `(a₁, a₂, c)` with `a₁ ∈ V₁`, `a₂ ∈ V₂`, `c ∈ V₃` and
`a₁ a₂ = c`.  The three classes are made disjoint by tagging a group element with the index of
its class, so the ambient vertex type is `G × Fin 3`.

## Main definitions

* `AsymmetricContainers.pcls` : the three vertex classes.
* `AsymmetricContainers.phyp` : the edges.

## Main results

* `AsymmetricContainers.phyp_deg` : the codegree condition, verified from the parameters
  `R = ε⁻²`, `q` and `b` used in the application.
-/

open Finset HypergraphContainers
open scoped Pointwise

namespace AsymmetricContainers

variable {G : Type*} [DecidableEq G]

/-- The copy of a set of group elements inside the class of index `i`. -/
def emb (i : Fin 3) (V : Finset G) : Finset (G × Fin 3) := V.image fun a => (a, i)

@[simp] lemma mem_emb {i : Fin 3} {V : Finset G} {p : G × Fin 3} :
    p ∈ emb i V ↔ p.1 ∈ V ∧ p.2 = i := by
  constructor
  · rintro hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    exact ⟨ha, rfl⟩
  · rintro ⟨h1, h2⟩
    exact mem_image.2 ⟨p.1, h1, by rw [← h2]⟩

@[simp] lemma card_emb (i : Fin 3) (V : Finset G) : (emb i V).card = V.card :=
  card_image_of_injective _ fun _ _ h => (Prod.ext_iff.1 h).1

lemma disjoint_emb {i j : Fin 3} (h : i ≠ j) (V W : Finset G) :
    Disjoint (emb i V) (emb j W) := by
  refine Finset.disjoint_left.2 fun p hp hp' => ?_
  rw [mem_emb] at hp hp'
  exact h (hp.2 ▸ hp'.2 ▸ rfl)

/-- The two early vertex classes of the product-set hypergraph. -/
def pV (V₁ V₂ : Finset G) (i : Fin 2) : Finset (G × Fin 3) :=
  if i = 0 then emb 0 V₁ else emb 1 V₂

@[simp] lemma pV_zero (V₁ V₂ : Finset G) : pV V₁ V₂ 0 = emb 0 V₁ := if_pos rfl

@[simp] lemma pV_one (V₁ V₂ : Finset G) : pV V₁ V₂ 1 = emb 1 V₂ := if_neg (by decide)

/-- The three vertex classes of the product-set hypergraph. -/
def pcls (V₁ V₂ V₃ : Finset G) : Classes (G × Fin 3) 2 where
  V := pV V₁ V₂
  Vl := emb 2 V₃
  disjoint_V := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using disjoint_emb (by decide) V₁ V₂
    · simpa using disjoint_emb (by decide) V₂ V₁
    · exact absurd rfl hij
  disjoint_Vl := by
    intro i
    fin_cases i
    · simpa using disjoint_emb (by decide) V₁ V₃
    · simpa using disjoint_emb (by decide) V₂ V₃

@[simp] lemma pcls_V (V₁ V₂ V₃ : Finset G) : (pcls V₁ V₂ V₃).V = pV V₁ V₂ := rfl
@[simp] lemma pcls_Vl (V₁ V₂ V₃ : Finset G) : (pcls V₁ V₂ V₃).Vl = emb 2 V₃ := rfl

variable [Group G]

/-- The edge of the product-set hypergraph attached to a pair. -/
def pedge (p : G × G) : Finset (G × Fin 3) := {(p.1, 0), (p.2, 1), (p.1 * p.2, 2)}

/-- The pairs giving an edge of the product-set hypergraph. -/
def ppairs (V₁ V₂ V₃ : Finset G) : Finset (G × G) :=
  (V₁ ×ˢ V₂).filter fun p => p.1 * p.2 ∈ V₃

/-- The edges of the product-set hypergraph. -/
def phyp (V₁ V₂ V₃ : Finset G) : Finset (Finset (G × Fin 3)) :=
  (ppairs V₁ V₂ V₃).image pedge

lemma mem_ppairs {V₁ V₂ V₃ : Finset G} {p : G × G} :
    p ∈ ppairs V₁ V₂ V₃ ↔ p.1 ∈ V₁ ∧ p.2 ∈ V₂ ∧ p.1 * p.2 ∈ V₃ := by
  simp only [ppairs, mem_filter, Finset.mem_product, and_assoc]

lemma mem_pedge {p : G × G} {x : G × Fin 3} :
    x ∈ pedge p ↔ x = (p.1, 0) ∨ x = (p.2, 1) ∨ x = (p.1 * p.2, 2) := by
  simp [pedge]

lemma pedge_injective : Function.Injective (pedge (G := G)) := by
  intro p p' h
  have h1 : ((p.1, 0) : G × Fin 3) ∈ pedge p' := by rw [← h, mem_pedge]; exact Or.inl rfl
  have h2 : ((p.2, 1) : G × Fin 3) ∈ pedge p' := by rw [← h, mem_pedge]; exact Or.inr (Or.inl rfl)
  rw [mem_pedge] at h1 h2
  refine Prod.ext ?_ ?_
  · rcases h1 with h | h | h
    · exact (Prod.mk.injEq _ _ _ _ ▸ h : p.1 = p'.1 ∧ _).1
    · simp at h
    · simp at h
  · rcases h2 with h | h | h
    · simp at h
    · exact (Prod.mk.injEq _ _ _ _ ▸ h : p.2 = p'.2 ∧ _).1
    · simp at h

@[simp] lemma card_phyp (V₁ V₂ V₃ : Finset G) :
    (phyp V₁ V₂ V₃).card = (ppairs V₁ V₂ V₃).card :=
  card_image_of_injective _ pedge_injective

/-! ### Edges of the product-set hypergraph -/

lemma pedge_fst {p : G × G} {T : Finset (G × Fin 3)} {a : G}
    (hT : T ⊆ pedge p) (ha : (a, (0 : Fin 3)) ∈ T) : a = p.1 := by
  have := mem_pedge.1 (hT ha)
  rcases this with h | h | h
  · exact (Prod.mk.injEq _ _ _ _ ▸ h : a = p.1 ∧ _).1
  · simp at h
  · simp at h

lemma pedge_snd {p : G × G} {T : Finset (G × Fin 3)} {a : G}
    (hT : T ⊆ pedge p) (ha : (a, (1 : Fin 3)) ∈ T) : a = p.2 := by
  have := mem_pedge.1 (hT ha)
  rcases this with h | h | h
  · simp at h
  · exact (Prod.mk.injEq _ _ _ _ ▸ h : a = p.2 ∧ _).1
  · simp at h

lemma pedge_mul {p : G × G} {T : Finset (G × Fin 3)} {a : G}
    (hT : T ⊆ pedge p) (ha : (a, (2 : Fin 3)) ∈ T) : a = p.1 * p.2 := by
  have := mem_pedge.1 (hT ha)
  rcases this with h | h | h
  · simp at h
  · simp at h
  · exact (Prod.mk.injEq _ _ _ _ ▸ h : a = p.1 * p.2 ∧ _).1

lemma pedge_subset_all {V₁ V₂ V₃ : Finset G} {p : G × G} (hp : p ∈ ppairs V₁ V₂ V₃) :
    pedge p ⊆ (pcls V₁ V₂ V₃).all := by
  rw [mem_ppairs] at hp
  intro x hx
  rw [mem_pedge] at hx
  rw [Classes.all, mem_union]
  rcases hx with rfl | rfl | rfl
  · exact Or.inl (mem_biUnion.2 ⟨0, mem_univ _, by simp [mem_emb, hp.1]⟩)
  · exact Or.inl (mem_biUnion.2 ⟨1, mem_univ _, by simp [mem_emb, hp.2.1]⟩)
  · exact Or.inr (by simp [mem_emb, hp.2.2])

lemma pedge_eq_of_snd {p : G × G} {z w : G × Fin 3} (hz : z ∈ pedge p) (hw : w ∈ pedge p)
    (h : z.2 = w.2) : z = w := by
  rcases mem_pedge.1 hz with rfl | rfl | rfl <;> rcases mem_pedge.1 hw with rfl | rfl | rfl <;>
    first
      | rfl
      | simp at h

lemma pedge_thin {V₁ V₂ V₃ : Finset G} (p : G × G) : (pcls V₁ V₂ V₃).Thin (pedge p) := by
  intro i
  refine card_le_one.2 fun x hx y hy => ?_
  rw [mem_inter] at hx hy
  refine pedge_eq_of_snd hx.1 hy.1 ?_
  have h : ∀ z : G × Fin 3, z ∈ (pcls V₁ V₂ V₃).V i → z.2 = (if i = 0 then 0 else 1) := by
    intro z hz
    rw [pcls_V, pV] at hz
    split_ifs at hz ⊢ <;> exact (mem_emb.1 hz).2
  rw [h x hx.2, h y hy.2]

lemma pedge_card_inter_Vl {V₁ V₂ V₃ : Finset G} (p : G × G) :
    (pedge p ∩ (pcls V₁ V₂ V₃).Vl).card ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  rw [mem_inter, pcls_Vl] at hx hy
  exact pedge_eq_of_snd hx.1 hy.1 (by rw [(mem_emb.1 hx.2).2, (mem_emb.1 hy.2).2])

lemma card_filter_phyp (V₁ V₂ V₃ : Finset G) (T : Finset (G × Fin 3)) :
    ((phyp V₁ V₂ V₃).filter fun E => T ⊆ E).card
      = ((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card := by
  rw [phyp, Finset.filter_image, card_image_of_injective _ pedge_injective]

/-! ### Codegrees of the product-set hypergraph -/

variable {V₁ V₂ V₃ : Finset G} {T : Finset (G × Fin 3)}

lemma pdeg_le_V2 {a : G} (ha : (a, (0 : Fin 3)) ∈ T) :
    ((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card ≤ V₂.card := by
  refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp p' hp' hEq => ?_)
  · rw [mem_coe, mem_filter, mem_ppairs] at hp
    exact hp.1.2.1
  · rw [mem_coe, mem_filter] at hp hp'
    exact Prod.ext (by rw [← pedge_fst hp.2 ha, ← pedge_fst hp'.2 ha]) hEq

lemma pdeg_le_V1 {a : G} (ha : (a, (1 : Fin 3)) ∈ T) :
    ((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card ≤ V₁.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' hEq => ?_)
  · rw [mem_coe, mem_filter, mem_ppairs] at hp
    exact hp.1.1
  · rw [mem_coe, mem_filter] at hp hp'
    exact Prod.ext hEq (by rw [← pedge_snd hp.2 ha, ← pedge_snd hp'.2 ha])

lemma pdeg_le_V1' {a : G} (ha : (a, (2 : Fin 3)) ∈ T) :
    ((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card ≤ V₁.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' hEq => ?_)
  · rw [mem_coe, mem_filter, mem_ppairs] at hp
    exact hp.1.1
  · rw [mem_coe, mem_filter] at hp hp'
    have h1 := pedge_mul hp.2 ha
    have h2 := pedge_mul hp'.2 ha
    refine Prod.ext hEq ?_
    have : p.1 * p.2 = p'.1 * p'.2 := by rw [← h1, ← h2]
    rw [hEq] at this
    exact mul_left_cancel this

lemma pdeg_le_V2' {a : G} (ha : (a, (2 : Fin 3)) ∈ T) :
    ((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card ≤ V₂.card := by
  refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp p' hp' hEq => ?_)
  · rw [mem_coe, mem_filter, mem_ppairs] at hp
    exact hp.1.2.1
  · rw [mem_coe, mem_filter] at hp hp'
    have h1 := pedge_mul hp.2 ha
    have h2 := pedge_mul hp'.2 ha
    refine Prod.ext ?_ hEq
    have : p.1 * p.2 = p'.1 * p'.2 := by rw [← h1, ← h2]
    rw [hEq] at this
    exact mul_right_cancel this

lemma pdeg_le_one_01 {a c : G} (ha : (a, (0 : Fin 3)) ∈ T) (hc : (c, (1 : Fin 3)) ∈ T) :
    ((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card ≤ 1 := by
  refine card_le_one.2 fun p hp p' hp' => ?_
  rw [mem_filter] at hp hp'
  exact Prod.ext (by rw [← pedge_fst hp.2 ha, ← pedge_fst hp'.2 ha])
    (by rw [← pedge_snd hp.2 hc, ← pedge_snd hp'.2 hc])

lemma pdeg_le_one_02 {a c : G} (ha : (a, (0 : Fin 3)) ∈ T) (hc : (c, (2 : Fin 3)) ∈ T) :
    ((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card ≤ 1 := by
  refine card_le_one.2 fun p hp p' hp' => ?_
  rw [mem_filter] at hp hp'
  have hfst : p.1 = p'.1 := by rw [← pedge_fst hp.2 ha, ← pedge_fst hp'.2 ha]
  refine Prod.ext hfst ?_
  have hmul : p.1 * p.2 = p'.1 * p'.2 := by rw [← pedge_mul hp.2 hc, ← pedge_mul hp'.2 hc]
  rw [hfst] at hmul
  exact mul_left_cancel hmul

lemma pdeg_le_one_12 {a c : G} (ha : (a, (1 : Fin 3)) ∈ T) (hc : (c, (2 : Fin 3)) ∈ T) :
    ((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card ≤ 1 := by
  refine card_le_one.2 fun p hp p' hp' => ?_
  rw [mem_filter] at hp hp'
  have hsnd : p.2 = p'.2 := by rw [← pedge_snd hp.2 ha, ← pedge_snd hp'.2 ha]
  refine Prod.ext ?_ hsnd
  have hmul : p.1 * p.2 = p'.1 * p'.2 := by rw [← pedge_mul hp.2 hc, ← pedge_mul hp'.2 hc]
  rw [hsnd] at hmul
  exact mul_right_cancel hmul

omit [Group G] in
lemma exists_of_mem_pf {i : Fin 2} (h : i ∈ ((pcls V₁ V₂ V₃).pf T).1) :
    ∃ a : G, (a, (if i = 0 then (0 : Fin 3) else 1)) ∈ T := by
  obtain ⟨x, hx⟩ := (pcls V₁ V₂ V₃).mem_pf_fst.1 h
  rw [mem_inter, pcls_V, pV] at hx
  refine ⟨x.1, ?_⟩
  split_ifs at hx ⊢ <;>
    · rw [← (mem_emb.1 hx.2).2]
      exact hx.1

omit [Group G] in
lemma exists_of_pf_snd (h : 0 < ((pcls V₁ V₂ V₃).pf T).2) : ∃ a : G, (a, (2 : Fin 3)) ∈ T := by
  rw [Classes.pf_snd, card_pos] at h
  obtain ⟨x, hx⟩ := h
  rw [mem_inter, pcls_Vl] at hx
  exact ⟨x.1, by rw [← (mem_emb.1 hx.2).2]; exact hx.1⟩

/-! ### The codegree condition -/

private lemma le_div_mul_one {L C D : ℝ} (hD : 0 < D) (h : L * D ≤ C) : L ≤ C / D * 1 := by
  rw [mul_one, le_div_iff₀ hD]
  exact h

private lemma le_div_mul_div {L C D Q Mv : ℝ} (hD : 0 < D) (hQ : 0 < Q)
    (h : L * (D * Q) ≤ C * Mv) : L ≤ C / D * (Mv / Q) := by
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  exact h

omit [Group G] in
lemma card_pcls_V0 (V₁ V₂ V₃ : Finset G) : ((pcls V₁ V₂ V₃).V 0).card = V₁.card := by
  rw [pcls_V, pV_zero, card_emb]

omit [Group G] in
lemma card_pcls_V1 (V₁ V₂ V₃ : Finset G) : ((pcls V₁ V₂ V₃).V 1).card = V₂.card := by
  rw [pcls_V, pV_one, card_emb]

/-- **The codegree condition** for the product-set hypergraph, from the parameters used in the
application: `R ε² = 1`, `e(𝓗) ≥ ε² |V₁| |V₂|`, `q ≤ max {|V₁|, |V₂|}`, `b ≤ min {|V₁|, |V₂|}`
and `q ≤ b²`. -/
lemma phyp_deg {R ε : ℝ} {q b m : ℕ} (hR : 0 < R) (hRε : R * ε ^ 2 = 1)
    (hE : ε ^ 2 * V₁.card * V₂.card ≤ ((phyp V₁ V₂ V₃).card : ℝ))
    (hqmax : q ≤ max V₁.card V₂.card) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m)
    (hb1 : 1 ≤ b) (hbV1 : b ≤ V₁.card) (hbV2 : b ≤ V₂.card) (hbq : q ≤ b * b) :
    ∀ y : Prof 2, y ≠ (∅, 0) → y.2 ≤ 1 → ∀ T ⊆ (pcls V₁ V₂ V₃).all, (pcls V₁ V₂ V₃).Thin T →
      (pcls V₁ V₂ V₃).pf T = y →
      (((phyp V₁ V₂ V₃).filter fun E => T ⊆ E).card : ℝ) ≤
        R * (phyp V₁ V₂ V₃).card * (b : ℝ) ^ sz y /
          ((b : ℝ) * ((m : ℝ) ^ y.2 * ∏ i ∈ y.1, (((pcls V₁ V₂ V₃).V i).card : ℝ))) *
          (if 0 < y.2 then (m : ℝ) / q else 1) := by
  intro y hy0 hy2 T _ _ hpf
  have hB1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hBpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hMpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hQpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hBN1 : (b : ℝ) ≤ (V₁.card : ℝ) := by exact_mod_cast hbV1
  have hBN2 : (b : ℝ) ≤ (V₂.card : ℝ) := by exact_mod_cast hbV2
  have hN1pos : (0 : ℝ) < (V₁.card : ℝ) := lt_of_lt_of_le hBpos hBN1
  have hN2pos : (0 : ℝ) < (V₂.card : ℝ) := lt_of_lt_of_le hBpos hBN2
  have hQB : (q : ℝ) ≤ (b : ℝ) * b := by exact_mod_cast hbq
  have hcore : (V₁.card : ℝ) * V₂.card ≤ R * (phyp V₁ V₂ V₃).card := by
    have h := mul_le_mul_of_nonneg_left hE hR.le
    have heq : R * (ε ^ 2 * (V₁.card : ℝ) * V₂.card) = (V₁.card : ℝ) * V₂.card := by
      rw [show R * (ε ^ 2 * (V₁.card : ℝ) * V₂.card)
        = (R * ε ^ 2) * ((V₁.card : ℝ) * V₂.card) by ring, hRε, one_mul]
    rw [heq] at h
    exact h
  have hepos : (0 : ℝ) ≤ R * (phyp V₁ V₂ V₃).card := le_trans (by positivity) hcore
  have hLHS : (((phyp V₁ V₂ V₃).filter fun E => T ⊆ E).card : ℝ)
      = (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) := by
    rw [card_filter_phyp]
  have hh0 : (0 : Fin 2) ∈ y.1 → ∃ a : G, (a, (0 : Fin 3)) ∈ T := by
    intro h
    have := exists_of_mem_pf (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (T := T) (i := 0)
      (by rw [hpf]; exact h)
    simpa using this
  have hh1 : (1 : Fin 2) ∈ y.1 → ∃ a : G, (a, (1 : Fin 3)) ∈ T := by
    intro h
    have := exists_of_mem_pf (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (T := T) (i := 1)
      (by rw [hpf]; exact h)
    simpa using this
  have hh2 : 0 < y.2 → ∃ a : G, (a, (2 : Fin 3)) ∈ T := fun h =>
    exists_of_pf_snd (by rw [hpf]; exact h)
  have hy1cases : y.1 = ∅ ∨ y.1 = {0} ∨ y.1 = {1} ∨ y.1 = {0, 1} := by
    by_cases h0 : (0 : Fin 2) ∈ y.1 <;> by_cases h1 : (1 : Fin 2) ∈ y.1
    · exact Or.inr (Or.inr (Or.inr (by ext j; fin_cases j <;> simp [h0, h1])))
    · exact Or.inr (Or.inl (by ext j; fin_cases j <;> simp [h0, h1]))
    · exact Or.inr (Or.inr (Or.inl (by ext j; fin_cases j <;> simp [h0, h1])))
    · exact Or.inl (by ext j; fin_cases j <;> simp [h0, h1])
  have hy2cases : y.2 = 0 ∨ y.2 = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 hy2
  rw [hLHS]
  rcases hy1cases with h1 | h1 | h1 | h1 <;> rcases hy2cases with h2 | h2
  · exact absurd (Prod.ext h1 h2) hy0
  · -- y = (∅, 1)
    obtain ⟨c, hc⟩ := hh2 (by rw [h2]; exact Nat.one_pos)
    simp only [sz]
    rw [h1, h2]
    simp only [card_empty, Nat.zero_add, pow_one, Finset.prod_empty, mul_one, Nat.one_pos,
      if_true]
    refine le_div_mul_div (by positivity) hQpos ?_
    rcases le_max_iff.1 hqmax with hcase | hcase
    · have hL : (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) ≤ (V₂.card : ℝ) := by
        exact_mod_cast pdeg_le_V2' hc
      have hqN : (q : ℝ) ≤ (V₁.card : ℝ) := by exact_mod_cast hcase
      linarith [mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ (b : ℝ) * m * q by positivity),
        mul_le_mul_of_nonneg_left hqN (show (0 : ℝ) ≤ (V₂.card : ℝ) * b * m by positivity),
        mul_le_mul_of_nonneg_right hcore (show (0 : ℝ) ≤ (b : ℝ) * m by positivity)]
    · have hL : (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) ≤ (V₁.card : ℝ) := by
        exact_mod_cast pdeg_le_V1' hc
      have hqN : (q : ℝ) ≤ (V₂.card : ℝ) := by exact_mod_cast hcase
      linarith [mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ (b : ℝ) * m * q by positivity),
        mul_le_mul_of_nonneg_left hqN (show (0 : ℝ) ≤ (V₁.card : ℝ) * b * m by positivity),
        mul_le_mul_of_nonneg_right hcore (show (0 : ℝ) ≤ (b : ℝ) * m by positivity)]
  · -- y = ({0}, 0)
    obtain ⟨a, ha⟩ := hh0 (by rw [h1]; exact mem_singleton_self 0)
    simp only [sz]
    rw [h1, h2]
    simp only [card_singleton, Nat.add_zero, pow_zero, one_mul, Finset.prod_singleton, pow_one,
      Nat.lt_irrefl, if_false, card_pcls_V0]
    refine le_div_mul_one (by positivity) ?_
    have hL : (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) ≤ (V₂.card : ℝ) := by
      exact_mod_cast pdeg_le_V2 ha
    linarith [mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ (b : ℝ) * (V₁.card : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hcore hBpos.le]
  · -- y = ({0}, 1)
    obtain ⟨c, hc⟩ := hh2 (by rw [h2]; exact Nat.one_pos)
    obtain ⟨a, ha⟩ := hh0 (by rw [h1]; exact mem_singleton_self 0)
    simp only [sz]
    rw [h1, h2]
    simp only [card_singleton, pow_one, Finset.prod_singleton, Nat.one_pos, if_true,
      card_pcls_V0]
    rw [show ((b : ℝ)) ^ (1 + 1) = (b : ℝ) * b by ring]
    refine le_div_mul_div (by positivity) hQpos ?_
    have hL : (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) ≤ 1 := by
      exact_mod_cast pdeg_le_one_02 ha hc
    have hNB : (V₁.card : ℝ) * b ≤ R * (phyp V₁ V₂ V₃).card :=
      le_trans (mul_le_mul_of_nonneg_left hBN2 hN1pos.le) hcore
    linarith [mul_le_mul_of_nonneg_right hL
        (show (0 : ℝ) ≤ (b : ℝ) * ((m : ℝ) * (V₁.card : ℝ)) * q by positivity),
      mul_le_mul_of_nonneg_right hQB
        (show (0 : ℝ) ≤ (b : ℝ) * (m : ℝ) * (V₁.card : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hNB (show (0 : ℝ) ≤ (b : ℝ) * (b : ℝ) * (m : ℝ) by positivity)]
  · -- y = ({1}, 0)
    obtain ⟨a, ha⟩ := hh1 (by rw [h1]; exact mem_singleton_self 1)
    simp only [sz]
    rw [h1, h2]
    simp only [card_singleton, Nat.add_zero, pow_zero, one_mul, Finset.prod_singleton, pow_one,
      Nat.lt_irrefl, if_false, card_pcls_V1]
    refine le_div_mul_one (by positivity) ?_
    have hL : (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) ≤ (V₁.card : ℝ) := by
      exact_mod_cast pdeg_le_V1 ha
    linarith [mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ (b : ℝ) * (V₂.card : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hcore hBpos.le]
  · -- y = ({1}, 1)
    obtain ⟨c, hc⟩ := hh2 (by rw [h2]; exact Nat.one_pos)
    obtain ⟨a, ha⟩ := hh1 (by rw [h1]; exact mem_singleton_self 1)
    simp only [sz]
    rw [h1, h2]
    simp only [card_singleton, pow_one, Finset.prod_singleton, Nat.one_pos, if_true,
      card_pcls_V1]
    rw [show ((b : ℝ)) ^ (1 + 1) = (b : ℝ) * b by ring]
    refine le_div_mul_div (by positivity) hQpos ?_
    have hL : (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) ≤ 1 := by
      exact_mod_cast pdeg_le_one_12 ha hc
    have hNB : (V₂.card : ℝ) * b ≤ R * (phyp V₁ V₂ V₃).card := by
      have h := mul_le_mul_of_nonneg_left hBN1 hN2pos.le
      linarith [hcore, h]
    linarith [mul_le_mul_of_nonneg_right hL
        (show (0 : ℝ) ≤ (b : ℝ) * ((m : ℝ) * (V₂.card : ℝ)) * q by positivity),
      mul_le_mul_of_nonneg_right hQB
        (show (0 : ℝ) ≤ (b : ℝ) * (m : ℝ) * (V₂.card : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hNB (show (0 : ℝ) ≤ (b : ℝ) * (b : ℝ) * (m : ℝ) by positivity)]
  · -- y = ({0, 1}, 0)
    obtain ⟨a, ha⟩ := hh0 (by rw [h1]; exact mem_insert_self 0 {1})
    obtain ⟨c, hc⟩ := hh1 (by rw [h1]; exact mem_insert_of_mem (mem_singleton_self 1))
    simp only [sz]
    rw [h1, h2, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      show (({0, 1} : Finset (Fin 2))).card = 2 from by decide]
    simp only [Nat.add_zero, pow_zero, one_mul, Nat.lt_irrefl, if_false, card_pcls_V0,
      card_pcls_V1]
    rw [show ((b : ℝ)) ^ 2 = (b : ℝ) * b by ring]
    refine le_div_mul_one (by positivity) ?_
    have hL : (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) ≤ 1 := by
      exact_mod_cast pdeg_le_one_01 ha hc
    linarith [mul_le_mul_of_nonneg_right hL
        (show (0 : ℝ) ≤ (b : ℝ) * ((V₁.card : ℝ) * (V₂.card : ℝ)) by positivity),
      mul_le_mul_of_nonneg_left hcore hBpos.le,
      mul_le_mul_of_nonneg_right hB1 (mul_nonneg hepos hBpos.le)]
  · -- y = ({0, 1}, 1)
    obtain ⟨a, ha⟩ := hh0 (by rw [h1]; exact mem_insert_self 0 {1})
    obtain ⟨c, hc⟩ := hh1 (by rw [h1]; exact mem_insert_of_mem (mem_singleton_self 1))
    simp only [sz]
    rw [h1, h2, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      show (({0, 1} : Finset (Fin 2))).card = 2 from by decide]
    simp only [pow_one, Nat.one_pos, if_true, card_pcls_V0, card_pcls_V1]
    rw [show ((b : ℝ)) ^ (2 + 1) = (b : ℝ) * b * b by ring]
    refine le_div_mul_div (by positivity) hQpos ?_
    have hL : (((ppairs V₁ V₂ V₃).filter fun p => T ⊆ pedge p).card : ℝ) ≤ 1 := by
      exact_mod_cast pdeg_le_one_01 ha hc
    linarith [mul_le_mul_of_nonneg_right hL
        (show (0 : ℝ) ≤ (b : ℝ) * ((m : ℝ) * ((V₁.card : ℝ) * (V₂.card : ℝ))) * q by positivity),
      mul_le_mul_of_nonneg_right hQB
        (show (0 : ℝ) ≤ (b : ℝ) * (m : ℝ) * ((V₁.card : ℝ) * (V₂.card : ℝ)) by positivity),
      mul_le_mul_of_nonneg_left hcore
        (show (0 : ℝ) ≤ (b : ℝ) * (b : ℝ) * (b : ℝ) * (m : ℝ) by positivity)]

/-! ### From tagged vertices back to group elements -/

/-- The number of subsets of `V` with at most `b` elements is at most `(b + 1)(|V| + 1) ^ b`. -/
lemma card_smallSubsets_le {α : Type*} (V : Finset α) (b : ℕ) :
    (V.powerset.filter fun T => T.card ≤ b).card ≤ (b + 1) * (V.card + 1) ^ b := by
  classical
  have hsub : (V.powerset.filter fun T => T.card ≤ b) ⊆
      (Finset.range (b + 1)).biUnion fun j => V.powersetCard j := by
    intro T hT
    rw [mem_filter, mem_powerset] at hT
    exact mem_biUnion.2 ⟨T.card, mem_range.2 (Nat.lt_succ_of_le hT.2),
      Finset.mem_powersetCard.2 ⟨hT.1, rfl⟩⟩
  refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
  calc ∑ j ∈ Finset.range (b + 1), (V.powersetCard j).card
      = ∑ j ∈ Finset.range (b + 1), V.card.choose j := by
        simp only [Finset.card_powersetCard]
    _ ≤ ∑ _j ∈ Finset.range (b + 1), (V.card + 1) ^ b := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine le_trans (Nat.choose_le_pow _ _) ?_
        refine le_trans (Nat.pow_le_pow_left (Nat.le_succ _) j) ?_
        exact Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le _))
          (Nat.lt_succ_iff.1 (mem_range.1 hj))
    _ = (b + 1) * (V.card + 1) ^ b := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

section Deemb

variable {G : Type*} [DecidableEq G]

/-- The set of group elements underlying a subset of one of the tagged classes. -/
def deemb (W : Finset (G × Fin 3)) : Finset G := W.image Prod.fst

lemma deemb_subset {i : Fin 3} {V : Finset G} {W : Finset (G × Fin 3)} (h : W ⊆ emb i V) :
    deemb W ⊆ V := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
  exact (mem_emb.1 (h hx)).1

lemma emb_deemb {i : Fin 3} {V : Finset G} {W : Finset (G × Fin 3)} (h : W ⊆ emb i V) :
    emb i (deemb W) = W := by
  ext p
  rw [mem_emb]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx, hx'⟩ := mem_image.1 h1
    have : x = p := Prod.ext hx' (by rw [(mem_emb.1 (h hx)).2, h2])
    exact this ▸ hx
  · intro hp
    exact ⟨mem_image.2 ⟨p, hp, rfl⟩, (mem_emb.1 (h hp)).2⟩

lemma card_deemb {i : Fin 3} {V : Finset G} {W : Finset (G × Fin 3)} (h : W ⊆ emb i V) :
    (deemb W).card = W.card := by
  conv_rhs => rw [← emb_deemb h]
  rw [card_emb]

lemma subset_deemb {i : Fin 3} {U : Finset G} {W : Finset (G × Fin 3)} (h : emb i U ⊆ W) :
    U ⊆ deemb W := by
  intro a ha
  exact mem_image.2 ⟨(a, i), h (mem_emb.2 ⟨ha, rfl⟩), rfl⟩

end Deemb

/-! ### One step of the container tree -/

variable {G : Type*} [DecidableEq G] [Group G]

/-- The independent set attached to a pair `(X₁, X₂)` at a node. -/
def pindep (X₁ X₂ V₃ : Finset G) : Finset (G × Fin 3) :=
  emb 0 X₁ ∪ emb 1 X₂ ∪ emb 2 (V₃ \ (X₁ * X₂))

lemma pindep_mem_indepSets {V₁ V₂ V₃ X₁ X₂ : Finset G} {m : ℕ} (hX1 : X₁ ⊆ V₁) (hX2 : X₂ ⊆ V₂)
    (hm : (X₁ * X₂).card ≤ m) :
    pindep X₁ X₂ V₃ ∈ indepSets (pcls V₁ V₂ V₃) (phyp V₁ V₂ V₃) m := by
  classical
  rw [mem_indepSets']
  refine ⟨mem_indepFinsets.2 ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [pindep, mem_union, mem_union] at hx
    rw [Classes.all, mem_union]
    rcases hx with (hx | hx) | hx
    · exact Or.inl (mem_biUnion.2 ⟨0, mem_univ _, by
        rw [pcls_V, pV_zero, mem_emb]
        exact ⟨hX1 (mem_emb.1 hx).1, (mem_emb.1 hx).2⟩⟩)
    · exact Or.inl (mem_biUnion.2 ⟨1, mem_univ _, by
        rw [pcls_V, pV_one, mem_emb]
        exact ⟨hX2 (mem_emb.1 hx).1, (mem_emb.1 hx).2⟩⟩)
    · refine Or.inr ?_
      rw [pcls_Vl, mem_emb]
      exact ⟨(mem_sdiff.1 (mem_emb.1 hx).1).1, (mem_emb.1 hx).2⟩
  · intro E hE hsub
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hE
    have h0 : ((p.1, (0 : Fin 3)) : G × Fin 3) ∈ pindep X₁ X₂ V₃ :=
      hsub (mem_pedge.2 (Or.inl rfl))
    have h1 : ((p.2, (1 : Fin 3)) : G × Fin 3) ∈ pindep X₁ X₂ V₃ :=
      hsub (mem_pedge.2 (Or.inr (Or.inl rfl)))
    have h2 : ((p.1 * p.2, (2 : Fin 3)) : G × Fin 3) ∈ pindep X₁ X₂ V₃ :=
      hsub (mem_pedge.2 (Or.inr (Or.inr rfl)))
    rw [pindep, mem_union, mem_union] at h0 h1 h2
    have hp1 : p.1 ∈ X₁ := by
      rcases h0 with (h | h) | h
      · exact (mem_emb.1 h).1
      · exact absurd (mem_emb.1 h).2 (by simp)
      · exact absurd (mem_emb.1 h).2 (by simp)
    have hp2 : p.2 ∈ X₂ := by
      rcases h1 with (h | h) | h
      · exact absurd (mem_emb.1 h).2 (by simp)
      · exact (mem_emb.1 h).1
      · exact absurd (mem_emb.1 h).2 (by simp)
    have hp3 : p.1 * p.2 ∈ V₃ \ (X₁ * X₂) := by
      rcases h2 with (h | h) | h
      · exact absurd (mem_emb.1 h).2 (by simp)
      · exact absurd (mem_emb.1 h).2 (by simp)
      · exact (mem_emb.1 h).1
    exact (mem_sdiff.1 hp3).2 (Finset.mul_mem_mul hp1 hp2)
  · refine le_trans (le_trans (card_le_card ?_) (card_le_card (?_ :
      emb 2 (V₃ ∩ (X₁ * X₂)) ⊆ emb 2 (X₁ * X₂)))) (le_of_eq (card_emb 2 _)) |>.trans hm
    · intro x hx
      rw [mem_sdiff, pcls_Vl, mem_emb] at hx
      rw [mem_emb, mem_inter]
      refine ⟨⟨hx.1.1, ?_⟩, hx.1.2⟩
      by_contra hcon
      exact hx.2 (by
        rw [pindep, mem_union]
        refine Or.inr ?_
        rw [mem_emb]
        exact ⟨mem_sdiff.2 ⟨hx.1.1, hcon⟩, hx.1.2⟩)
    · exact fun x hx => mem_emb.2 ⟨(mem_inter.1 (mem_emb.1 hx).1).2, (mem_emb.1 hx).2⟩

/-- **One step of the container tree.**  At a node `(V₁, V₂, V₃)` satisfying the parameter
conditions, the container lemma produces a small family of children, each of which shrinks one of
the three classes, and which between them capture every pair `(X₁, X₂)` with small product set. -/
lemma node_step {V₁ V₂ V₃ : Finset G} {R ε : ℝ} {b q m : ℕ}
    (hR : 0 < R) (hRε : R * ε ^ 2 = 1)
    (hE : ε ^ 2 * V₁.card * V₂.card ≤ ((phyp V₁ V₂ V₃).card : ℝ))
    (hqmax : q ≤ max V₁.card V₂.card) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hb1 : 1 ≤ b) (hbV1 : b ≤ V₁.card) (hbV2 : b ≤ V₂.card) (hbq : q ≤ b * b) (hbm : b ≤ m) :
    ∃ 𝒞 : Finset (Finset G × Finset G × Finset G),
      𝒞.card ≤ ((b + 1) * (V₁.card + 1) ^ b) *
        (((b + 1) * (V₂.card + 1) ^ b) * ((b + 1) * (V₃.card + 1) ^ b)) ∧
      (∀ c ∈ 𝒞, c.1 ⊆ V₁ ∧ c.2.1 ⊆ V₂ ∧ c.2.2 ⊆ V₃ ∧
        ((c.1.card : ℝ) ≤ (1 - shrinkConst 2 1 R) * V₁.card ∨
          (c.2.1.card : ℝ) ≤ (1 - shrinkConst 2 1 R) * V₂.card ∨
          (c.2.2.card : ℝ) ≤ (V₃.card : ℝ) - shrinkConst 2 1 R * q)) ∧
      (∀ X₁ ⊆ V₁, ∀ X₂ ⊆ V₂, (X₁ * X₂).card ≤ m →
        ∃ c ∈ 𝒞, X₁ ⊆ c.1 ∧ X₂ ⊆ c.2.1 ∧ V₃ \ (X₁ * X₂) ⊆ c.2.2) := by
  classical
  have hm1 : 1 ≤ m := le_trans hb1 hbm
  have hne : (phyp V₁ V₂ V₃).Nonempty := by
    rw [← card_pos, Nat.pos_iff_ne_zero]
    intro hc
    rw [hc] at hE
    have hεne : ε ≠ 0 := by
      intro h
      rw [h] at hRε
      norm_num at hRε
    have hV1 : (0 : ℝ) < V₁.card := by exact_mod_cast lt_of_lt_of_le hb1 hbV1
    have hV2 : (0 : ℝ) < V₂.card := by exact_mod_cast lt_of_lt_of_le hb1 hbV2
    have h1 : (0 : ℝ) < ε ^ 2 * V₁.card * V₂.card := by positivity
    rw [Nat.cast_zero] at hE
    linarith
  have hsubE : ∀ E ∈ phyp V₁ V₂ V₃, E ⊆ (pcls V₁ V₂ V₃).all := by
    intro E hE'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hE'
    exact pedge_subset_all hp
  have hthinE : ∀ E ∈ phyp V₁ V₂ V₃, (pcls V₁ V₂ V₃).Thin E := by
    intro E hE'
    obtain ⟨p, -, rfl⟩ := mem_image.1 hE'
    exact pedge_thin p
  have hlastE : ∀ E ∈ phyp V₁ V₂ V₃, (E ∩ (pcls V₁ V₂ V₃).Vl).card ≤ 1 := by
    intro E hE'
    obtain ⟨p, -, rfl⟩ := mem_image.1 hE'
    exact pedge_card_inter_Vl p
  have hV0 : (pcls V₁ V₂ V₃).V 0 = emb 0 V₁ := by rw [pcls_V, pV_zero]
  have hV1' : (pcls V₁ V₂ V₃).V 1 = emb 1 V₂ := by rw [pcls_V, pV_one]
  have hbVC : ∀ i : Fin 2, b ≤ ((pcls V₁ V₂ V₃).V i).card := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hV0, card_emb]; exact hbV1
    · have hi1 : i = 1 := by omega
      rw [hi1, hV1', card_emb]; exact hbV2
  obtain ⟨𝓢, g, f, hSsize, hgS, hfsub, hgf, hshr, -, -⟩ :=
    exists_asymmetric_containers_one (pcls V₁ V₂ V₃) hne hsubE hthinE hlastE hR hb1 hbVC hbm
      hq1 hqm (phyp_deg hR hRε hE hqmax hq1 hm1 hb1 hbV1 hbV2 hbq)
  refine ⟨𝓢.image fun S => (deemb ((f S).1 0), deemb ((f S).1 1), deemb ((f S).2)), ?_, ?_, ?_⟩
  · have hinj : 𝓢.card ≤
        ((((pcls V₁ V₂ V₃).V 0).powerset.filter fun T => T.card ≤ b) ×ˢ
          ((((pcls V₁ V₂ V₃).V 1).powerset.filter fun T => T.card ≤ b) ×ˢ
            (((pcls V₁ V₂ V₃).Vl).powerset.filter fun T => T.card ≤ b))).card := by
      refine Finset.card_le_card_of_injOn (fun S => (S.1 0, S.1 1, S.2)) (fun S hS => ?_)
        (fun S hS S' hS' hEq => ?_)
      · rw [mem_coe] at hS
        obtain ⟨h1, h2, h3⟩ := hSsize S hS
        simp only [mem_coe, Finset.mem_product]
        exact ⟨mem_filter.2 ⟨mem_powerset.2 (h1 0).1, (h1 0).2⟩,
          mem_filter.2 ⟨mem_powerset.2 (h1 1).1, (h1 1).2⟩,
          mem_filter.2 ⟨mem_powerset.2 h2, h3⟩⟩
      · simp only [Prod.mk.injEq] at hEq
        refine Prod.ext (funext fun i => ?_) hEq.2.2
        by_cases hi : i = 0
        · rw [hi]; exact hEq.1
        · have hi1 : i = 1 := by omega
          rw [hi1]; exact hEq.2.1
    refine le_trans card_image_le (le_trans hinj ?_)
    rw [Finset.card_product, Finset.card_product]
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · rw [← card_pcls_V0 V₁ V₂ V₃]; exact card_smallSubsets_le _ _
    · rw [← card_pcls_V1 V₁ V₂ V₃]; exact card_smallSubsets_le _ _
    · rw [pcls_Vl, ← card_emb 2 V₃]; exact card_smallSubsets_le _ _
  · intro c hc
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hc
    obtain ⟨hsub1, hsub2⟩ := hfsub S hS
    have hs0 : (f S).1 0 ⊆ emb 0 V₁ := hV0 ▸ hsub1 0
    have hs1 : (f S).1 1 ⊆ emb 1 V₂ := hV1' ▸ hsub1 1
    have hs2 : (f S).2 ⊆ emb 2 V₃ := (pcls_Vl V₁ V₂ V₃) ▸ hsub2
    refine ⟨deemb_subset hs0, deemb_subset hs1, deemb_subset hs2, ?_⟩
    rcases hshr S hS with hi | hi
    · rw [Fin.exists_fin_two] at hi
      rcases hi with hi | hi
      · refine Or.inl ?_
        rw [card_deemb hs0]
        rw [card_pcls_V0] at hi
        exact hi
      · refine Or.inr (Or.inl ?_)
        rw [card_deemb hs1]
        rw [card_pcls_V1] at hi
        exact hi
    · refine Or.inr (Or.inr ?_)
      rw [card_deemb hs2]
      rw [pcls_Vl, card_emb] at hi
      exact hi
  · intro X₁ hX1 X₂ hX2 hmX
    have hI := pindep_mem_indepSets (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) hX1 hX2 hmX
    obtain ⟨h1, h2, h3⟩ := hgf _ hI
    refine ⟨_, mem_image_of_mem _ (hgS _ hI), ?_, ?_, ?_⟩
    · refine subset_deemb (i := 0) (le_trans ?_ (h1 0).2)
      intro x hx
      rw [mem_inter, hV0]
      exact ⟨by rw [pindep]; exact mem_union_left _ (mem_union_left _ hx),
        mem_emb.2 ⟨hX1 (mem_emb.1 hx).1, (mem_emb.1 hx).2⟩⟩
    · refine subset_deemb (i := 1) (le_trans ?_ (h1 1).2)
      intro x hx
      rw [mem_inter, hV1']
      exact ⟨by rw [pindep]; exact mem_union_left _ (mem_union_right _ hx),
        mem_emb.2 ⟨hX2 (mem_emb.1 hx).1, (mem_emb.1 hx).2⟩⟩
    · refine subset_deemb (i := 2) (le_trans ?_ h3)
      intro x hx
      rw [mem_inter, pcls_Vl]
      exact ⟨by rw [pindep]; exact mem_union_right _ hx,
        mem_emb.2 ⟨(mem_sdiff.1 (mem_emb.1 hx).1).1, (mem_emb.1 hx).2⟩⟩

end AsymmetricContainers
