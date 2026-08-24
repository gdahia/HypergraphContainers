/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Descent

/-!
# The multipartite asymmetric container lemma

This file proves the multipartite asymmetric container lemma: for an `r`-partite,
`(1, …, 1, r₀)`-bounded hypergraph satisfying a codegree condition, the independent sets missing
at most `m` vertices of the last class are described by small fingerprints whose containers are
smaller than the whole vertex set, either by a proportion in one of the first `r - 1` classes or
by `δ q` vertices in the last one.

The `r` vertex classes are recorded as `n = r - 1` early classes `C.V i` together with a last
class `C.Vl`; profiles are elements of `Prof n`.

## Main results

* `AsymmetricContainers.exists_asymmetric_containers` : the container lemma.
-/

open Finset HypergraphContainers

namespace AsymmetricContainers

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The independent sets of `𝓗` that miss at most `m` vertices of the last class.

Unlike `HypergraphContainers.indepFinsets`, this family is **not** downward closed: the slack
condition `MissesFew` is upward closed in `I`, so shrinking a member can leave the family.  This
is why the objects described by the container lemma are the *traces* of these sets on the classes
rather than an order ideal. -/
def indepSets (C : Classes α n) (𝓗 : Finset (Finset α)) (m : ℕ) : Finset (Finset α) :=
  C.all.powerset.filter fun I => (∀ E ∈ 𝓗, ¬ E ⊆ I) ∧ (C.Vl \ I).card ≤ m

lemma mem_indepSets {C : Classes α n} {𝓗 : Finset (Finset α)} {m : ℕ} {I : Finset α} :
    I ∈ indepSets C 𝓗 m ↔
      I ⊆ C.all ∧ (∀ E ∈ 𝓗, ¬ E ⊆ I) ∧ (C.Vl \ I).card ≤ m := by
  simp only [indepSets, mem_filter, mem_powerset]

/-- The slack condition cutting down the independent sets described by the container lemma: `I`
misses at most `m` vertices of the last class. -/
def MissesFew (C : Classes α n) (m : ℕ) (I : Finset α) : Prop := (C.Vl \ I).card ≤ m

lemma missesFew_mono {C : Classes α n} {m m' : ℕ} {I : Finset α} (h : m ≤ m')
    (hI : MissesFew C m I) : MissesFew C m' I := le_trans hI h

/-- `indepSets` is the `Finset` of independent sets of `𝓗` inside `C.all`, in the sense of
`HypergraphContainers.indepFinsets`, that additionally satisfy the slack condition
`MissesFew`. -/
lemma mem_indepSets' {C : Classes α n} {𝓗 : Finset (Finset α)} {m : ℕ} {I : Finset α} :
    I ∈ indepSets C 𝓗 m ↔ I ∈ indepFinsets C.all 𝓗 ∧ MissesFew C m I := by
  simp only [mem_indepSets, mem_indepFinsets, MissesFew, and_assoc]

lemma coe_indepSets (C : Classes α n) (𝓗 : Finset (Finset α)) (m : ℕ) :
    ↑(indepSets C 𝓗 m) = {I ∈ indepFinsets C.all 𝓗 | MissesFew C m I} := by
  ext I
  rw [Finset.mem_coe, Set.mem_sep_iff, mem_indepSets']

lemma indepFinsets_of_mem_indepSets {C : Classes α n} {𝓗 : Finset (Finset α)} {m : ℕ}
    {I : Finset α} (h : I ∈ indepSets C 𝓗 m) : I ∈ indepFinsets C.all 𝓗 := (mem_indepSets'.1 h).1

lemma missesFew_of_mem_indepSets {C : Classes α n} {𝓗 : Finset (Finset α)} {m : ℕ} {I : Finset α}
    (h : I ∈ indepSets C 𝓗 m) : MissesFew C m I := (mem_indepSets'.1 h).2

/-- `indepSets` is antitone in the hypergraph. -/
lemma indepSets_mono {C : Classes α n} {𝓗 𝓖 : Finset (Finset α)} {m : ℕ} (h : 𝓗 ⊆ 𝓖) :
    indepSets C 𝓖 m ⊆ indepSets C 𝓗 m := fun _ hI ↦
  mem_indepSets'.2 ⟨indepFinsets_mono h (mem_indepSets'.1 hI).1, (mem_indepSets'.1 hI).2⟩

/-- `indepSets` is monotone in the slack. -/
lemma indepSets_mono_m {C : Classes α n} {𝓗 : Finset (Finset α)} {m m' : ℕ} (h : m ≤ m') :
    indepSets C 𝓗 m ⊆ indepSets C 𝓗 m' := fun _ hI ↦
  mem_indepSets'.2 ⟨(mem_indepSets'.1 hI).1, missesFew_mono h (mem_indepSets'.1 hI).2⟩

/-- The shrink `δ = min {1/2, γ_k / R}` produced by the container lemma, with
`γ_k = 2 ^ (-12 k²)` and `k = r + r₀ - 1 = n + r₀`. -/
noncomputable def shrinkConst (n r₀ : ℕ) (R : ℝ) : ℝ :=
  min (1 / 2) (1 / (2 ^ (12 * (n + r₀) ^ 2) * R))

/-- A subset of the vertex set is determined by its traces on the classes. -/
lemma eq_of_inter_eq {C : Classes α n} {X Y : Finset α} (hX : X ⊆ C.all) (hY : Y ⊆ C.all)
    (h1 : ∀ i, X ∩ C.V i = Y ∩ C.V i) (h2 : X ∩ C.Vl = Y ∩ C.Vl) : X = Y := by
  have key : ∀ (U W : Finset α), U ⊆ C.all → (∀ i, U ∩ C.V i = W ∩ C.V i) →
      U ∩ C.Vl = W ∩ C.Vl → U ⊆ W := by
    intro U W hU hi hl v hv
    have := hU hv
    rw [Classes.all, mem_union] at this
    rcases this with h | h
    · obtain ⟨i, _, hvi⟩ := mem_biUnion.1 h
      have : v ∈ U ∩ C.V i := mem_inter.2 ⟨hv, hvi⟩
      rw [hi i] at this
      exact (mem_inter.1 this).1
    · have : v ∈ U ∩ C.Vl := mem_inter.2 ⟨hv, h⟩
      rw [hl] at this
      exact (mem_inter.1 this).1
  exact Subset.antisymm (key X Y hX h1 h2)
    (key Y X hY (fun i => (h1 i).symm) h2.symm)

/-- The container attached to a stopped coordinate and its set of negative answers. -/
def container (C : Classes α n) (j : Coord n) (W : Finset α) :
    (Fin n → Finset α) × Finset α :=
  (fun i => if j = some i then C.V i \ W else C.V i, if j = none then C.Vl \ W else C.Vl)

@[simp] lemma container_fst (C : Classes α n) (j : Coord n) (W : Finset α) (i : Fin n) :
    (container C j W).1 i = if j = some i then C.V i \ W else C.V i := rfl

@[simp] lemma container_snd (C : Classes α n) (j : Coord n) (W : Finset α) :
    (container C j W).2 = if j = none then C.Vl \ W else C.Vl := rfl

/-- **Pigeonhole on profiles**: some profile class carries a `1 / (2 ^ n (r₀ + 1))` fraction of
the edges. -/
lemma exists_profile_class (C : Classes α n) {𝓗 : Finset (Finset α)} {r₀ : ℕ}
    (hlast : ∀ E ∈ 𝓗, (E ∩ C.Vl).card ≤ r₀) :
    ∃ z : Prof n, z.2 ≤ r₀ ∧
      𝓗.card ≤ 2 ^ n * (r₀ + 1) * (𝓗.filter fun E => C.pf E = z).card := by
  classical
  set t : Finset (Prof n) := (Finset.univ : Finset (Fin n)).powerset ×ˢ Finset.range (r₀ + 1)
    with ht
  have hmaps : ∀ E ∈ 𝓗, C.pf E ∈ t := by
    intro E hE
    rw [ht, Finset.mem_product]
    exact ⟨mem_powerset.2 (subset_univ _), mem_range.2 (Nat.lt_succ_of_le (hlast E hE))⟩
  have htcard : t.card = 2 ^ n * (r₀ + 1) := by
    rw [ht, Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
      Finset.card_range]
  have htne : t.Nonempty := by
    refine ⟨(∅, 0), ?_⟩
    rw [ht, Finset.mem_product]
    exact ⟨mem_powerset.2 (empty_subset _), mem_range.2 (Nat.succ_pos _)⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have key : ∃ z ∈ t, 𝓗.card ≤ t.card * (𝓗.filter fun E => C.pf E = z).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ z ∈ t, t.card * (𝓗.filter fun E => C.pf E = z).card < ∑ _z ∈ t, 𝓗.card :=
      Finset.sum_lt_sum_of_nonempty htne hcon
    rw [← Finset.mul_sum, ← hsum, Finset.sum_const, smul_eq_mul] at h1
    exact absurd h1 (lt_irrefl _)
  obtain ⟨z, hzt, hz⟩ := key
  refine ⟨z, ?_, ?_⟩
  · rw [ht, Finset.mem_product] at hzt
    exact Nat.lt_succ_iff.1 (mem_range.1 hzt.2)
  · rwa [htcard] at hz

/-- **The multipartite asymmetric container lemma.**

Let `𝓗` be a nonempty `(1, …, 1, r₀)`-bounded hypergraph on `V₁ ⊔ ⋯ ⊔ V_{n} ⊔ Vₗ`, and let
`1 ≤ b ≤ min {|V₁|, …, |Vₙ|, m}` and `1 ≤ q ≤ m`.  If every nonzero profile `y` satisfies the
codegree condition, then the independent sets of `𝓗` missing at most `m` vertices of `Vₗ` admit
fingerprints `S` of size at most `b` in each early class and at most `r₀ b` in the last one,
together with containers `A ⊇ I` shrinking either an early class by a proportion `δ` or the last
class by `δ q` vertices; and a class `Vᵢ` can carry a fingerprint vertex only if the shrink
happens at a class of index at least `i`. -/
theorem exists_asymmetric_containers {r₀ : ℕ} (C : Classes α n) (hr₀ : 1 ≤ r₀)
    {𝓗 : Finset (Finset α)} (h𝓗 : 𝓗.Nonempty)
    (hsub : ∀ E ∈ 𝓗, E ⊆ C.all) (hthin : ∀ E ∈ 𝓗, C.Thin E)
    (hlast : ∀ E ∈ 𝓗, (E ∩ C.Vl).card ≤ r₀)
    {R : ℝ} (hR : 0 < R) {b q m : ℕ} (hb : 1 ≤ b) (hbV : ∀ i, b ≤ (C.V i).card) (hbm : b ≤ m)
    (hq : 1 ≤ q) (hqm : q ≤ m)
    (hdeg : ∀ y : Prof n, y ≠ (∅, 0) → y.2 ≤ r₀ → ∀ T ⊆ C.all, C.Thin T → C.pf T = y →
      ((𝓗.filter fun E => T ⊆ E).card : ℝ) ≤
        R * 𝓗.card * (b : ℝ) ^ sz y /
          ((b : ℝ) * ((m : ℝ) ^ y.2 * ∏ i ∈ y.1, ((C.V i).card : ℝ))) *
          (if 0 < y.2 then (m : ℝ) / q else 1)) :
    ∃ (𝓢 : Finset ((Fin n → Finset α) × Finset α))
      (g : Finset α → (Fin n → Finset α) × Finset α)
      (f : ((Fin n → Finset α) × Finset α) → (Fin n → Finset α) × Finset α),
      (∀ S ∈ 𝓢, (∀ i, S.1 i ⊆ C.V i ∧ (S.1 i).card ≤ b) ∧ S.2 ⊆ C.Vl ∧ S.2.card ≤ r₀ * b) ∧
      (∀ I ∈ indepSets C 𝓗 m, g I ∈ 𝓢) ∧
      (∀ S ∈ 𝓢, (∀ i, (f S).1 i ⊆ C.V i) ∧ (f S).2 ⊆ C.Vl) ∧
      (∀ I ∈ indepSets C 𝓗 m, (∀ i, (g I).1 i ⊆ I ∩ C.V i ∧ I ∩ C.V i ⊆ (f (g I)).1 i) ∧
        (g I).2 ⊆ I ∩ C.Vl ∧ I ∩ C.Vl ⊆ (f (g I)).2) ∧
      (∀ S ∈ 𝓢, (∃ i, (((f S).1 i).card : ℝ) ≤ (1 - shrinkConst n r₀ R) * (C.V i).card) ∨
        (((f S).2.card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q)) ∧
      (∀ S ∈ 𝓢, ∀ i, (S.1 i).Nonempty →
        (∃ j, i ≤ j ∧ (((f S).1 j).card : ℝ) ≤ (1 - shrinkConst n r₀ R) * (C.V j).card) ∨
          (((f S).2.card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q)) ∧
      (∀ S ∈ 𝓢, S.2.Nonempty → (((f S).2.card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q)) := by
  classical
  obtain ⟨z, hz2, hzcard⟩ := exists_profile_class C hlast
  set Pn : ℕ := 2 ^ n * (r₀ + 1) with hPndef
  set 𝓗z : Finset (Finset α) := 𝓗.filter fun E => C.pf E = z with h𝓗zdef
  have h𝓗zsub : 𝓗z ⊆ 𝓗 := filter_subset _ _
  have hPnpos : 0 < Pn := by positivity
  have h𝓗zne : 𝓗z.Nonempty := by
    rw [← card_pos]
    by_contra hc
    rw [Nat.not_lt, Nat.le_zero] at hc
    rw [hc, Nat.mul_zero, Nat.le_zero] at hzcard
    exact absurd (card_pos.2 h𝓗) (by rw [hzcard]; exact lt_irrefl 0)
  -- the descent attached to an independent set
  set Dsc : Descent α n := ⟨C, b, m, q, (Pn : ℝ) * R, 𝓗z, z⟩ with hDscdef
  have hDok : ∀ I ∈ indepSets C 𝓗 m, Dsc.Ok I := by
    intro I hI
    obtain ⟨hIall, hIindep, hIm⟩ := mem_indepSets.1 hI
    refine ⟨hb, hbV, hbm, hq, hqm, by positivity, h𝓗zne,
      fun E hE => hsub E (h𝓗zsub hE), fun E hE => hthin E (h𝓗zsub hE),
      fun E hE => (mem_filter.1 hE).2, fun E hE => hIindep E (h𝓗zsub hE), hIm, ?_⟩
    intro T hT hthinT hneT hprofT
    have hy1 : C.pf T ≠ (∅, 0) := by
      intro hc
      refine hneT.ne_empty (eq_of_inter_eq hT (empty_subset _) (fun i => ?_) ?_)
      · rw [empty_inter, ← not_nonempty_iff_eq_empty]
        intro hne
        have : i ∈ (C.pf T).1 := C.mem_pf_fst.2 hne
        rw [hc] at this
        exact absurd this (notMem_empty i)
      · have h2 : (C.pf T).2 = 0 := by rw [hc]
        rw [Classes.pf_snd, card_eq_zero] at h2
        rw [empty_inter]
        exact h2
    have hy2 : (C.pf T).2 ≤ r₀ := le_trans hprofT.2 hz2
    have h1 := hdeg (C.pf T) hy1 hy2 T hT hthinT rfl
    have h2 : (deg 𝓗z ∅ T : ℝ) ≤ ((𝓗.filter fun E => T ⊆ E).card : ℝ) := by
      refine Nat.cast_le.2 (card_le_card fun E hE => ?_)
      rw [mem_filter] at hE ⊢
      exact ⟨h𝓗zsub hE.1, by simpa using hE.2⟩
    refine le_trans (le_trans h2 h1) ?_
    have hbase : R * 𝓗.card ≤ (Pn : ℝ) * R * 𝓗z.card := by
      have : ((𝓗.card : ℝ)) ≤ (Pn : ℝ) * 𝓗z.card := by exact_mod_cast hzcard
      nlinarith [hR, this]
    have hrest : (0 : ℝ) ≤ (b : ℝ) ^ sz (C.pf T) /
        ((b : ℝ) * ((m : ℝ) ^ (C.pf T).2 * ∏ i ∈ (C.pf T).1, ((C.V i).card : ℝ))) *
        (if 0 < (C.pf T).2 then (m : ℝ) / q else 1) := by
      have h3 : (0 : ℝ) ≤ (if 0 < (C.pf T).2 then (m : ℝ) / q else 1) := by
        split_ifs <;> positivity
      have h4 : (0 : ℝ) ≤ (b : ℝ) ^ sz (C.pf T) /
          ((b : ℝ) * ((m : ℝ) ^ (C.pf T).2 * ∏ i ∈ (C.pf T).1, ((C.V i).card : ℝ))) := by
        positivity
      positivity
    change _ ≤ Dsc.Phi (C.pf T)
    rw [Descent.Phi, Descent.wt]
    calc R * 𝓗.card * (b : ℝ) ^ sz (C.pf T) /
          ((b : ℝ) * ((m : ℝ) ^ (C.pf T).2 * ∏ i ∈ (C.pf T).1, ((C.V i).card : ℝ))) *
          (if 0 < (C.pf T).2 then (m : ℝ) / q else 1)
        = (R * 𝓗.card) * ((b : ℝ) ^ sz (C.pf T) /
            ((b : ℝ) * ((m : ℝ) ^ (C.pf T).2 * ∏ i ∈ (C.pf T).1, ((C.V i).card : ℝ))) *
            (if 0 < (C.pf T).2 then (m : ℝ) / q else 1)) := by ring
      _ ≤ ((Pn : ℝ) * R * 𝓗z.card) * ((b : ℝ) ^ sz (C.pf T) /
            ((b : ℝ) * ((m : ℝ) ^ (C.pf T).2 * ∏ i ∈ (C.pf T).1, ((C.V i).card : ℝ))) *
            (if 0 < (C.pf T).2 then (m : ℝ) / q else 1)) :=
          mul_le_mul_of_nonneg_right hbase hrest
      _ = Dsc.R * Dsc.Hz.card * (b : ℝ) ^ sz (C.pf T) /
            ((b : ℝ) * ((m : ℝ) ^ (C.pf T).2 * ∏ i ∈ (C.pf T).1, ((C.V i).card : ℝ))) *
            (if 0 < (C.pf T).2 then (m : ℝ) / q else 1) := by
          simp only [hDscdef]; ring
  -- the initial invariants
  have hDInv : ∀ I ∈ indepSets C 𝓗 m, Dsc.DInv I [] (coords z) ∅ 𝓗z := by
    intro I hI
    refine ⟨Compat.nil _, proper_coords z, sorted_coords z, ?_, ?_, subset_rfl, ?_, ?_, ?_,
      empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c' hc' _; simp at hc'
    · rw [lev_coords, List.length_nil, Nat.zero_add]
      exact le_rfl
    · intro E hE
      rw [sdiff_empty, lev_coords]
      exact le_of_eq (mem_filter.1 hE).2
    · intro T hT hthinT hneT hprofT
      rw [lev_coords] at hprofT
      exact (hDok I hI).degb T hT hthinT hneT hprofT
    · rw [Descent.beta_nil, one_mul]
    · intro i _; exact empty_inter _
    · intro i; rw [empty_inter, card_empty]; exact Nat.zero_le _
    · rw [empty_inter, card_empty, Nat.zero_add, lev_coords]
    · rw [lev_coords]
    · intro i hi; rw [empty_inter] at hi; simp at hi
    · intro hi; rw [empty_inter] at hi; simp at hi
  set out : Finset α → Finset α × Coord n × Finset α :=
    fun I => Dsc.descend I [] (coords z) ∅ 𝓗z with houtdef
  have hDOut : ∀ I ∈ indepSets C 𝓗 m, Dsc.DOut I ∅ (out I) :=
    fun I hI => Descent.descend_spec (hDok I hI) (coords z) [] ∅ 𝓗z (hDInv I hI)
  -- the constant in the shrink
  have hk1 : 1 ≤ n + r₀ := le_trans hr₀ (Nat.le_add_left _ _)
  have hkkle : sz z ≤ n + r₀ := by
    refine Nat.add_le_add ?_ hz2
    simpa using card_le_card (subset_univ z.1)
  have hexp : 1 + (sz z + 4) * sz z + (n + r₀) ≤ 12 * (n + r₀) ^ 2 := by nlinarith [hkkle, hk1]
  have hPnle : Pn ≤ 2 ^ (n + r₀) := by
    rw [hPndef, pow_add]
    exact Nat.mul_le_mul (le_refl _) (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hnat : 2 ^ (1 + (sz z + 4) * sz z) * Pn ≤ 2 ^ (12 * (n + r₀) ^ 2) := by
    calc 2 ^ (1 + (sz z + 4) * sz z) * Pn ≤ 2 ^ (1 + (sz z + 4) * sz z) * 2 ^ (n + r₀) :=
          Nat.mul_le_mul (le_refl _) hPnle
      _ = 2 ^ (1 + (sz z + 4) * sz z + (n + r₀)) := by rw [← pow_add]
      _ ≤ 2 ^ (12 * (n + r₀) ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hLam : ∀ I : Finset α, (2 : ℝ) * (4 * Dsc.kap) ^ Dsc.kk * Dsc.R
      ≤ 2 ^ (12 * (n + r₀) ^ 2) * R := by
    intro I
    have hkap : Dsc.kap = (2 : ℝ) ^ (sz z + 2) := rfl
    have hkk : Dsc.kk = sz z := rfl
    have hRR : Dsc.R = (Pn : ℝ) * R := rfl
    have h1 : (4 : ℝ) * (2 : ℝ) ^ (sz z + 2) = 2 ^ (sz z + 4) := by
      rw [pow_add, pow_add]; ring
    have hcast : ((2 : ℝ) ^ (1 + (sz z + 4) * sz z)) * (Pn : ℝ)
        ≤ (2 : ℝ) ^ (12 * (n + r₀) ^ 2) := by exact_mod_cast hnat
    rw [hkap, hkk, hRR, h1, ← pow_mul]
    have h2 : (2 : ℝ) * 2 ^ ((sz z + 4) * sz z) = 2 ^ (1 + (sz z + 4) * sz z) := by
      rw [pow_add, pow_one]
    calc (2 : ℝ) * 2 ^ ((sz z + 4) * sz z) * ((Pn : ℝ) * R)
        = ((2 : ℝ) ^ (1 + (sz z + 4) * sz z) * (Pn : ℝ)) * R := by rw [← h2]; ring
      _ ≤ (2 : ℝ) ^ (12 * (n + r₀) ^ 2) * R := mul_le_mul_of_nonneg_right hcast hR.le
  -- the shrink at the stopped coordinate
  have hshrink : ∀ I ∈ indepSets C 𝓗 m,
      shrinkConst n r₀ R * (Dsc.w' (out I).2.1 : ℝ) ≤ ((out I).2.2.card : ℝ) := by
    intro I hI
    have hsh := (hDOut I hI).shrink
    have hΛpos : (0 : ℝ) < 2 * (4 * Dsc.kap) ^ Dsc.kk * Dsc.R := by
      have h1 : (0 : ℝ) < Dsc.kap := Dsc.kap_pos
      have h2 : (0 : ℝ) < Dsc.R := by
        change (0 : ℝ) < (Pn : ℝ) * R
        have : (0 : ℝ) < (Pn : ℝ) := by exact_mod_cast hPnpos
        positivity
      positivity
    have hbig : (0 : ℝ) < 2 ^ (12 * (n + r₀) ^ 2) * R := by positivity
    have hδ : shrinkConst n r₀ R ≤ 1 / (2 * (4 * Dsc.kap) ^ Dsc.kk * Dsc.R) :=
      le_trans (min_le_right _ _) (one_div_le_one_div_of_le hΛpos (hLam I))
    have hwnn : (0 : ℝ) ≤ (Dsc.w' (out I).2.1 : ℝ) := by positivity
    calc shrinkConst n r₀ R * (Dsc.w' (out I).2.1 : ℝ)
        ≤ (1 / (2 * (4 * Dsc.kap) ^ Dsc.kk * Dsc.R)) *
            (Dsc.w' (out I).2.1 : ℝ) := mul_le_mul_of_nonneg_right hδ hwnn
      _ = (Dsc.w' (out I).2.1 : ℝ) / (2 * (4 * Dsc.kap) ^ Dsc.kk * Dsc.R) := by
          ring
      _ ≤ ((out I).2.2.card : ℝ) := by
          rw [div_le_iff₀ hΛpos]
          calc (Dsc.w' (out I).2.1 : ℝ)
              ≤ 2 * (4 * Dsc.kap) ^ Dsc.kk * Dsc.R * ((out I).2.2.card : ℝ) := hsh
            _ = ((out I).2.2.card : ℝ) * (2 * (4 * Dsc.kap) ^ Dsc.kk * Dsc.R) := by
                ring
  -- the fingerprint and the containers
  set g : Finset α → (Fin n → Finset α) × Finset α :=
    fun I => (fun i => (out I).1 ∩ C.V i, (out I).1 ∩ C.Vl) with hgdef
  have hg1 : ∀ (I : Finset α) (i : Fin n), (g I).1 i = (out I).1 ∩ C.V i := fun _ _ => rfl
  have hg2 : ∀ I : Finset α, (g I).2 = (out I).1 ∩ C.Vl := fun _ => rfl
  have hdet : ∀ I ∈ indepSets C 𝓗 m, ∀ J ∈ indepSets C 𝓗 m, g I = g J → out I = out J := by
    intro I hI J hJ hgIJ
    have hPI : (out I).1 ⊆ I := (hDOut I hI).PI
    have hPJ : (out J).1 ⊆ J := (hDOut J hJ).PI
    have heq : (out I).1 = (out J).1 :=
      eq_of_inter_eq (hPI.trans (mem_indepSets.1 hI).1) (hPJ.trans (mem_indepSets.1 hJ).1)
        (fun i => congrFun (congrArg Prod.fst hgIJ) i) (congrArg Prod.snd hgIJ)
    exact Descent.descend_congr hPI (by rw [heq]; exact hPJ) (coords z) [] ∅ 𝓗z
      subset_rfl (by rw [← heq])
  set f : ((Fin n → Finset α) × Finset α) → (Fin n → Finset α) × Finset α :=
    fun S => if h : ∃ I ∈ indepSets C 𝓗 m, g I = S then
      container C (out h.choose).2.1 (out h.choose).2.2
    else (fun i => C.V i, C.Vl) with hfdef
  have hfg : ∀ I ∈ indepSets C 𝓗 m, f (g I) = container C (out I).2.1 (out I).2.2 := by
    intro I hI
    have hex : ∃ J ∈ indepSets C 𝓗 m, g J = g I := ⟨I, hI, rfl⟩
    have hbeta : f (g I) = if h : ∃ J ∈ indepSets C 𝓗 m, g J = g I then
        container C (out h.choose).2.1 (out h.choose).2.2 else (fun i => C.V i, C.Vl) := rfl
    rw [hbeta, dif_pos hex]
    obtain ⟨hJmem, hJg⟩ := hex.choose_spec
    rw [hdet _ hJmem _ hI hJg]
  -- the shrink, in the two possible cases
  have hcase : ∀ I ∈ indepSets C 𝓗 m,
      (∃ i, (out I).2.1 = some i ∧
        (((C.V i \ (out I).2.2).card : ℝ) ≤ (1 - shrinkConst n r₀ R) * (C.V i).card)) ∨
      ((out I).2.1 = none ∧
        (((C.Vl \ (out I).2.2).card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q)) := by
    intro I hI
    have hsh := hshrink I hI
    have hWsub : (out I).2.2 ⊆ C.cls (out I).2.1 := (hDOut I hI).Wsub
    cases hj : (out I).2.1 with
    | some i =>
        refine Or.inl ⟨i, rfl, ?_⟩
        have hW : (out I).2.2 ⊆ C.V i := by rw [hj] at hWsub; exact hWsub
        have h1 : shrinkConst n r₀ R * ((C.V i).card : ℝ) ≤ ((out I).2.2.card : ℝ) := by
          rw [hj] at hsh; exact hsh
        rw [card_sdiff, Finset.inter_eq_left.2 hW,
          Nat.cast_sub (card_le_card hW)]
        linarith
    | none =>
        refine Or.inr ⟨rfl, ?_⟩
        have hW : (out I).2.2 ⊆ C.Vl := by rw [hj] at hWsub; exact hWsub
        have h1 : shrinkConst n r₀ R * (q : ℝ) ≤ ((out I).2.2.card : ℝ) := by
          rw [hj] at hsh; exact hsh
        rw [card_sdiff, Finset.inter_eq_left.2 hW,
          Nat.cast_sub (card_le_card hW)]
        linarith
  refine ⟨(indepSets C 𝓗 m).image g, g, f, ?_, fun I hI => mem_image_of_mem g hI, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro S hS
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hS
    refine ⟨fun i => ⟨by rw [hg1]; exact inter_subset_right,
      by rw [hg1]; exact (hDOut I hI).PV i⟩, by rw [hg2]; exact inter_subset_right, ?_⟩
    rw [hg2]
    calc ((out I).1 ∩ C.Vl).card ≤ b * z.2 := (hDOut I hI).Pl
      _ ≤ b * r₀ := Nat.mul_le_mul (le_refl _) hz2
      _ = r₀ * b := Nat.mul_comm _ _
  · intro S hS
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hS
    rw [hfg I hI]
    refine ⟨fun i => ?_, ?_⟩
    · rw [container_fst]; split_ifs
      · exact sdiff_subset
      · exact subset_rfl
    · rw [container_snd]; split_ifs
      · exact sdiff_subset
      · exact subset_rfl
  · intro I hI
    have hPI : (out I).1 ⊆ I := (hDOut I hI).PI
    have hWI : Disjoint (out I).2.2 I := (hDOut I hI).WI
    rw [hfg I hI]
    refine ⟨fun i => ⟨by rw [hg1]; exact inter_subset_inter hPI subset_rfl, ?_⟩,
      by rw [hg2]; exact inter_subset_inter hPI subset_rfl, ?_⟩
    · rw [container_fst]
      split_ifs
      · intro v hv
        rw [mem_inter] at hv
        exact mem_sdiff.2 ⟨hv.2, Finset.disjoint_right.1 hWI hv.1⟩
      · exact inter_subset_right
    · rw [container_snd]
      split_ifs
      · intro v hv
        rw [mem_inter] at hv
        exact mem_sdiff.2 ⟨hv.2, Finset.disjoint_right.1 hWI hv.1⟩
      · exact inter_subset_right
  · intro S hS
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hS
    rw [hfg I hI]
    rcases hcase I hI with ⟨i, hji, hi⟩ | ⟨hjn, hn⟩
    · exact Or.inl ⟨i, by rw [container_fst, if_pos hji]; exact hi⟩
    · exact Or.inr (by rw [container_snd, if_pos hjn]; exact hn)
  · intro S hS
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hS
    intro i hi
    rw [hg1] at hi
    have hple := (hDOut I hI).Ple i hi
    rw [hfg I hI]
    rcases hcase I hI with ⟨i', hji, hi'⟩ | ⟨hjn, hn⟩
    · refine Or.inl ⟨i', ?_, by rw [container_fst, if_pos hji]; exact hi'⟩
      rw [hji] at hple
      exact hple
    · exact Or.inr (by rw [container_snd, if_pos hjn]; exact hn)
  · intro S hS
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hS
    intro hne
    rw [hg2] at hne
    have hple2 := (hDOut I hI).Ple2 hne
    rw [hfg I hI]
    rcases hcase I hI with ⟨i', hji, _⟩ | ⟨hjn, hn⟩
    · exfalso
      rw [hji] at hple2
      exact hple2
    · rw [container_snd, if_pos hjn]; exact hn

/-- **The form used for small product sets.**  When `r₀ = 1` the fingerprint in the last class
also has at most `b` vertices, so the family of fingerprints is contained in
`∏ᵢ binom(Vᵢ, ≤ b)`.  This is the multipartite asymmetric container lemma in the shape used for
sets with small product set. -/
theorem exists_asymmetric_containers_one (C : Classes α n)
    {𝓗 : Finset (Finset α)} (h𝓗 : 𝓗.Nonempty)
    (hsub : ∀ E ∈ 𝓗, E ⊆ C.all) (hthin : ∀ E ∈ 𝓗, C.Thin E)
    (hlast : ∀ E ∈ 𝓗, (E ∩ C.Vl).card ≤ 1)
    {R : ℝ} (hR : 0 < R) {b q m : ℕ} (hb : 1 ≤ b) (hbV : ∀ i, b ≤ (C.V i).card) (hbm : b ≤ m)
    (hq : 1 ≤ q) (hqm : q ≤ m)
    (hdeg : ∀ y : Prof n, y ≠ (∅, 0) → y.2 ≤ 1 → ∀ T ⊆ C.all, C.Thin T → C.pf T = y →
      ((𝓗.filter fun E => T ⊆ E).card : ℝ) ≤
        R * 𝓗.card * (b : ℝ) ^ sz y /
          ((b : ℝ) * ((m : ℝ) ^ y.2 * ∏ i ∈ y.1, ((C.V i).card : ℝ))) *
          (if 0 < y.2 then (m : ℝ) / q else 1)) :
    ∃ (𝓢 : Finset ((Fin n → Finset α) × Finset α))
      (g : Finset α → (Fin n → Finset α) × Finset α)
      (f : ((Fin n → Finset α) × Finset α) → (Fin n → Finset α) × Finset α),
      (∀ S ∈ 𝓢, (∀ i, S.1 i ⊆ C.V i ∧ (S.1 i).card ≤ b) ∧ S.2 ⊆ C.Vl ∧ S.2.card ≤ b) ∧
      (∀ I ∈ indepSets C 𝓗 m, g I ∈ 𝓢) ∧
      (∀ S ∈ 𝓢, (∀ i, (f S).1 i ⊆ C.V i) ∧ (f S).2 ⊆ C.Vl) ∧
      (∀ I ∈ indepSets C 𝓗 m, (∀ i, (g I).1 i ⊆ I ∩ C.V i ∧ I ∩ C.V i ⊆ (f (g I)).1 i) ∧
        (g I).2 ⊆ I ∩ C.Vl ∧ I ∩ C.Vl ⊆ (f (g I)).2) ∧
      (∀ S ∈ 𝓢, (∃ i, (((f S).1 i).card : ℝ) ≤ (1 - shrinkConst n 1 R) * (C.V i).card) ∨
        (((f S).2.card : ℝ) ≤ C.Vl.card - shrinkConst n 1 R * q)) ∧
      (∀ S ∈ 𝓢, ∀ i, (S.1 i).Nonempty →
        (∃ j, i ≤ j ∧ (((f S).1 j).card : ℝ) ≤ (1 - shrinkConst n 1 R) * (C.V j).card) ∨
          (((f S).2.card : ℝ) ≤ C.Vl.card - shrinkConst n 1 R * q)) ∧
      (∀ S ∈ 𝓢, S.2.Nonempty → (((f S).2.card : ℝ) ≤ C.Vl.card - shrinkConst n 1 R * q)) := by
  obtain ⟨𝓢, g, f, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_asymmetric_containers C le_rfl h𝓗 hsub hthin hlast hR hb hbV hbm hq hqm hdeg
  refine ⟨𝓢, g, f, fun S hS => ⟨(h1 S hS).1, (h1 S hS).2.1, ?_⟩, h2, h3, h4, h5, h6, h7⟩
  simpa using (h1 S hS).2.2

end AsymmetricContainers
