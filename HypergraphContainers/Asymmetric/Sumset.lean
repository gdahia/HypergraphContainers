/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Main
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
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

open Finset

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

lemma exists_of_mem_pf {i : Fin 2} (h : i ∈ ((pcls V₁ V₂ V₃).pf T).1) :
    ∃ a : G, (a, (if i = 0 then (0 : Fin 3) else 1)) ∈ T := by
  obtain ⟨x, hx⟩ := (pcls V₁ V₂ V₃).mem_pf_fst.1 h
  rw [mem_inter, pcls_V, pV] at hx
  refine ⟨x.1, ?_⟩
  split_ifs at hx ⊢ <;>
    · rw [← (mem_emb.1 hx.2).2]
      exact hx.1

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

@[simp] lemma card_pcls_V0 (V₁ V₂ V₃ : Finset G) : ((pcls V₁ V₂ V₃).V 0).card = V₁.card := by
  rw [pcls_V, pV_zero, card_emb]

@[simp] lemma card_pcls_V1 (V₁ V₂ V₃ : Finset G) : ((pcls V₁ V₂ V₃).V 1).card = V₂.card := by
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

end AsymmetricContainers
