/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Sprinkle.Prob

/-!
# The switching estimate

This file proves the combinatorial heart of the sprinkling argument: a *switching* inequality
comparing the weighted number of `t`-element edges produced by one round of sampling with the
weighted number of singleton edges produced by the same round.

Fix a family `𝓚` of subsets of a finite set `C` and a subfamily `𝓖' ⊆ 𝓚` all of whose edges have
at most `k` vertices. Given a sample `X`, one forms

* `nextK X 𝓚 = Min {E \ X : E ∈ 𝓚}`, the minimal edges that survive the sample, and
* `refn X 𝓚 𝓖' = {F ∈ nextK X 𝓚 : F ⊆ F' for some F' ∈ Min {E \ X : E ∈ 𝓖'}}`.

`HypergraphContainers.Sprinkle.switching` bounds the weighted number of pairs `(X, F)` with
`F ∈ refn X 𝓚 𝓖'` of size `t` in terms of the weighted number of pairs `(J, {u})` with `{u}` a
singleton edge of `nextK J 𝓚`, at the cost of a factor `(q/p) ^ (t - 1)` and of the number of sets
of at most `k - t` vertices of `C`.

The injection sends `(X, F)` to `(X ∪ F ∖ {u}, {u}, E' ∖ F)`, where `u` is a chosen vertex of `F`
and `E'` is a chosen edge of `𝓖'` for which `E' ∖ X` is a *minimal* surviving edge containing `F`.
It is injective because `F` can be recovered from the image: writing `Z = X ∪ F` and `D = E' ∖ F`,
`F` consists of the vertices of `Z` outside `D` that belong to *every* edge of `𝓖'` inside
`Z ∪ D`. This is `HypergraphContainers.Sprinkle.decode_eq`.

## Main definitions

* `minl 𝓐` : the `⊆`-minimal members of `𝓐`.
* `nextK X 𝓚`, `refn X 𝓚 𝓖'` : one round of the process.
* `one 𝓗` : the one-element members of `𝓗`.
* `elt F`, `gpick X F 𝓖'`, `decode Z D 𝓖'` : the choices made by the injection and its inverse.

## Main results

* `switching` : the switching inequality.
-/

@[expose] public section

open Finset

namespace HypergraphContainers.Sprinkle

open HypergraphContainers

variable {α : Type*} [DecidableEq α] {p q : ℝ} {C X F J E : Finset α}
  {𝓐 𝓗 𝓚 𝓖 𝓖' : Finset (Finset α)}

/-! ### Minimal edges -/

/-- The family of `⊆`-minimal members of `𝓐`. -/
def minl (𝓐 : Finset (Finset α)) : Finset (Finset α) := {E ∈ 𝓐 | ∀ F ∈ 𝓐, ¬ F ⊂ E}

@[simp]
lemma mem_minl : E ∈ minl 𝓐 ↔ E ∈ 𝓐 ∧ ∀ F ∈ 𝓐, ¬ F ⊂ E := Finset.mem_filter

lemma minl_subset : minl 𝓐 ⊆ 𝓐 := Finset.filter_subset ..

/-- Every member of a finite family contains a minimal one. -/
lemma exists_mem_minl_subset (hE : E ∈ 𝓐) : ∃ F ∈ minl 𝓐, F ⊆ E := by
  classical
  obtain ⟨F, hF, hmin⟩ :=
    Finset.exists_min_image {G ∈ 𝓐 | G ⊆ E} Finset.card ⟨E, Finset.mem_filter.2 ⟨hE, le_rfl⟩⟩
  obtain ⟨hF𝓐, hFE⟩ := Finset.mem_filter.1 hF
  refine ⟨F, mem_minl.2 ⟨hF𝓐, fun G hG hGF ↦ ?_⟩, hFE⟩
  have hmem : G ∈ {G ∈ 𝓐 | G ⊆ E} := Finset.mem_filter.2 ⟨hG, hGF.subset.trans hFE⟩
  exact absurd (hmin G hmem) (not_le.2 (Finset.card_lt_card hGF))

/-- Passing to minimal edges does not change the independent sets. -/
lemma indep_minl (C : Finset α) (𝓐 : Finset (Finset α)) : indep C (minl 𝓐) = indep C 𝓐 :=
  indep_eq_indep (fun _ hE ↦ exists_mem_minl_subset hE)
    (fun E hE ↦ ⟨E, minl_subset hE, Finset.Subset.refl E⟩)

/-! ### One round of the process -/

/-- The minimal edges of `𝓚` that survive the sample `X`. -/
def nextK (X : Finset α) (𝓚 : Finset (Finset α)) : Finset (Finset α) := minl (sdiffEdges X 𝓚)

/-- The members of `nextK X 𝓚` that lie inside a minimal surviving edge of `𝓖'`. -/
def refn (X : Finset α) (𝓚 𝓖' : Finset (Finset α)) : Finset (Finset α) :=
  {F ∈ nextK X 𝓚 | ∃ F' ∈ minl (sdiffEdges X 𝓖'), F ⊆ F'}

@[simp]
lemma mem_refn : F ∈ refn X 𝓚 𝓖' ↔ F ∈ nextK X 𝓚 ∧ ∃ F' ∈ minl (sdiffEdges X 𝓖'), F ⊆ F' :=
  Finset.mem_filter

lemma refn_subset : refn X 𝓚 𝓖' ⊆ nextK X 𝓚 := Finset.filter_subset ..

lemma nextK_disjoint (hF : F ∈ nextK X 𝓚) : Disjoint F X := by
  obtain ⟨E, -, rfl⟩ := mem_sdiffEdges.1 (minl_subset hF)
  exact Finset.sdiff_disjoint

lemma nextK_subset_ground (h𝓚C : ∀ E ∈ 𝓚, E ⊆ C) (hF : F ∈ nextK X 𝓚) : F ⊆ C :=
  subset_of_mem_sdiffEdges h𝓚C (minl_subset hF)

/-- Independence is unchanged by one round: the sets independent in `nextK X 𝓚` are those whose
union with `X` is independent in `𝓚`. -/
lemma indep_nextK (X : Finset α) (𝓚 : Finset (Finset α)) :
    indep C (nextK X 𝓚) = indep C (sdiffEdges X 𝓚) := indep_minl C _

/-! ### One-element edges -/

/-- The one-element members of `𝓗`. -/
def one (𝓗 : Finset (Finset α)) : Finset (Finset α) := {E ∈ 𝓗 | E.card = 1}

omit [DecidableEq α] in
@[simp]
lemma mem_one : E ∈ one 𝓗 ↔ E ∈ 𝓗 ∧ E.card = 1 := Finset.mem_filter

/-- Singleton edges are counted by their vertex. -/
lemma one_eq_image_sing (h𝓗 : ∀ E ∈ 𝓗, E ⊆ C) :
    one 𝓗 = (sing C 𝓗).image (fun v ↦ ({v} : Finset α)) := by
  ext E
  simp only [mem_one, Finset.mem_image, mem_sing]
  constructor
  · rintro ⟨hE, hcard⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
    exact ⟨v, ⟨h𝓗 _ hE (Finset.mem_singleton_self v), hE⟩, rfl⟩
  · rintro ⟨v, ⟨-, hv⟩, rfl⟩
    exact ⟨hv, Finset.card_singleton v⟩

lemma card_one (h𝓗 : ∀ E ∈ 𝓗, E ⊆ C) : (one 𝓗).card = (sing C 𝓗).card := by
  rw [one_eq_image_sing h𝓗,
    Finset.card_image_of_injective _ (fun a b h ↦ Finset.singleton_injective h)]

/-! ### The choices made by the injection -/

/-- A one-element subset of a nonempty finset, and `∅` otherwise. -/
noncomputable def elt (F : Finset α) : Finset α := if h : F.Nonempty then {h.choose} else ∅

omit [DecidableEq α] in
lemma elt_subset (F : Finset α) : elt F ⊆ F := by
  unfold elt
  split
  · rename_i h
    simpa using h.choose_spec
  · exact Finset.empty_subset _

omit [DecidableEq α] in
lemma card_elt (h : F.Nonempty) : (elt F).card = 1 := by
  unfold elt
  rw [dite_eq_left h, Finset.card_singleton]

omit [DecidableEq α] in
lemma elt_nonempty (h : F.Nonempty) : (elt F).Nonempty :=
  Finset.card_pos.1 (by rw [card_elt h]; norm_num)

open scoped Classical in
/-- A choice of an edge of `𝓖'` whose surviving part is a minimal surviving edge containing `F`. -/
noncomputable def gpick (X F : Finset α) (𝓖' : Finset (Finset α)) : Finset α :=
  if h : ∃ E ∈ 𝓖', F ⊆ E \ X ∧ E \ X ∈ minl (sdiffEdges X 𝓖') then h.choose else ∅

open scoped Classical in
lemma gpick_spec (h : ∃ E ∈ 𝓖', F ⊆ E \ X ∧ E \ X ∈ minl (sdiffEdges X 𝓖')) :
    gpick X F 𝓖' ∈ 𝓖' ∧ F ⊆ gpick X F 𝓖' \ X ∧
      gpick X F 𝓖' \ X ∈ minl (sdiffEdges X 𝓖') := by
  rw [gpick, dite_eq_left h]
  exact h.choose_spec

/-- The witness required by `gpick_spec` exists for every member of `refn X 𝓚 𝓖'`. -/
lemma exists_gpick (hF : F ∈ refn X 𝓚 𝓖') :
    ∃ E ∈ 𝓖', F ⊆ E \ X ∧ E \ X ∈ minl (sdiffEdges X 𝓖') := by
  obtain ⟨-, F', hF', hFF'⟩ := mem_refn.1 hF
  obtain ⟨E, hE, rfl⟩ := mem_sdiffEdges.1 (minl_subset hF')
  exact ⟨E, hE, hFF', hF'⟩

/-- The decoder: the vertices of `Z` outside `D` lying in every edge of `𝓖'` inside `Z ∪ D`. -/
def decode (Z D : Finset α) (𝓖' : Finset (Finset α)) : Finset α :=
  {x ∈ Z | x ∉ D ∧ ∀ E ∈ 𝓖', E ⊆ Z ∪ D → x ∈ E}

/-- **The image determines the preimage.** `F` is recovered from `X ∪ F` and `E' ∖ F`. -/
lemma decode_eq (hF : F ∈ refn X 𝓚 𝓖') :
    decode (X ∪ F) (gpick X F 𝓖' \ F) 𝓖' = F := by
  obtain ⟨hE'𝓖', hFF', hF'min⟩ := gpick_spec (exists_gpick hF)
  set E' := gpick X F 𝓖' with hE'def
  have hFE' : F ⊆ E' := hFF'.trans Finset.sdiff_subset
  have hZD : (X ∪ F) ∪ (E' \ F) = X ∪ (E' \ X) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hx | hx) | ⟨hx, -⟩)
      · exact Or.inl hx
      · by_cases hxX : x ∈ X
        · exact Or.inl hxX
        · exact Or.inr ⟨hFE' hx, hxX⟩
      · by_cases hxX : x ∈ X
        · exact Or.inl hxX
        · exact Or.inr ⟨hx, hxX⟩
    · rintro (hx | ⟨hx, hxX⟩)
      · exact Or.inl (Or.inl hx)
      · by_cases hxF : x ∈ F
        · exact Or.inl (Or.inr hxF)
        · exact Or.inr ⟨hx, hxF⟩
  ext x
  simp only [decode, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨-, hxD, hall⟩
    have hE'sub : E' ⊆ (X ∪ F) ∪ (E' \ F) := by
      intro y hy
      by_cases hyF : y ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hyF)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hy, hyF⟩)
    have hxE' : x ∈ E' := hall E' hE'𝓖' hE'sub
    by_contra hxF
    exact hxD ⟨hxE', hxF⟩
  · intro hxF
    refine ⟨Or.inr hxF, fun h ↦ h.2 hxF, fun E'' hE'' hsub ↦ ?_⟩
    rw [hZD] at hsub
    -- minimality of `E' \ X` forces `F ⊆ E' \ X ⊆ E''`
    have hcut : E'' \ X ∈ sdiffEdges X 𝓖' := mem_sdiffEdges.2 ⟨E'', hE'', rfl⟩
    have hsub' : E'' \ X ⊆ E' \ X := by
      intro y hy
      obtain ⟨hyE'', hyX⟩ := Finset.mem_sdiff.1 hy
      rcases Finset.mem_union.1 (hsub hyE'') with h | h
      · exact absurd h hyX
      · exact h
    have heq : E'' \ X = E' \ X := by
      by_contra hne
      exact (mem_minl.1 hF'min).2 _ hcut (Finset.ssubset_iff_subset_ne.2 ⟨hsub', hne⟩)
    have : F ⊆ E'' := by
      intro y hy
      have := hFF' hy
      rw [← heq] at this
      exact (Finset.mem_sdiff.1 this).1
    exact this hxF

/-! ### The structure of one switching step -/

section Step

variable (h𝓚C : ∀ E ∈ 𝓚, E ⊆ C)

/-- Removing the chosen vertex from `X ∪ F` leaves `X` together with the rest of `F`. -/
lemma union_sdiff_elt (hF : F ∈ nextK X 𝓚) :
    (X ∪ F) \ elt F = X ∪ (F \ elt F) := by
  have hdisj : Disjoint F X := nextK_disjoint hF
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxS⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hx, hxS⟩
  · rintro (hx | ⟨hx, hxS⟩)
    · exact ⟨Or.inl hx, fun hxS ↦ Finset.disjoint_left.1 hdisj (elt_subset F hxS) hx⟩
    · exact ⟨Or.inr hx, hxS⟩

include h𝓚C in
/-- The sample can be enlarged by all but one vertex of a minimal surviving edge. -/
lemma sdiff_elt_mem_indep (hX : X ∈ indep C 𝓚) (hF : F ∈ nextK X 𝓚) (hFne : F.Nonempty) :
    (X ∪ F) \ elt F ∈ indep C 𝓚 := by
  have hFC : F ⊆ C := nextK_subset_ground h𝓚C hF
  have hdisj : Disjoint F X := nextK_disjoint hF
  rw [union_sdiff_elt hF]
  refine mem_indep.2 ⟨Finset.union_subset (mem_indep.1 hX).1 (Finset.sdiff_subset.trans hFC), ?_⟩
  intro E hE hEsub
  have hcut : E \ X ∈ sdiffEdges X 𝓚 := mem_sdiffEdges.2 ⟨E, hE, rfl⟩
  have hss : E \ X ⊆ F \ elt F := by
    intro y hy
    obtain ⟨hyE, hyX⟩ := Finset.mem_sdiff.1 hy
    rcases Finset.mem_union.1 (hEsub hyE) with h | h
    · exact absurd h hyX
    · exact h
  have hproper : F \ elt F ⊂ F := by
    refine Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2 ?_
    obtain ⟨u, hu⟩ := elt_nonempty hFne
    exact ⟨u, elt_subset F hu, by simp [hu]⟩
  exact (mem_minl.1 hF).2 _ hcut (hss.trans_ssubset hproper)

include h𝓚C in
/-- After enlarging the sample, the removed vertex becomes a singleton edge. -/
lemma elt_mem_one_nextK (hX : X ∈ indep C 𝓚) (hF : F ∈ nextK X 𝓚) (hFne : F.Nonempty) :
    elt F ∈ one (nextK ((X ∪ F) \ elt F) 𝓚) := by
  set S := elt F with hS
  set J := (X ∪ F) \ S with hJ
  have hJindep : J ∈ indep C 𝓚 := sdiff_elt_mem_indep h𝓚C hX hF hFne
  have hJeq : J = X ∪ (F \ S) := union_sdiff_elt hF
  obtain ⟨E₀, hE₀, hE₀X⟩ := mem_sdiffEdges.1 (minl_subset hF)
  have hSF : S ⊆ F := elt_subset F
  have hmem : S ∈ sdiffEdges J 𝓚 := by
    refine mem_sdiffEdges.2 ⟨E₀, hE₀, ?_⟩
    have hstep : E₀ \ J = (E₀ \ X) \ (F \ S) := by
      rw [hJeq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hstep, hE₀X]
    ext x
    simp only [Finset.mem_sdiff, not_and, not_not]
    exact ⟨fun h ↦ h.2 h.1, fun h ↦ ⟨hSF h, fun _ ↦ h⟩⟩
  refine mem_one.2 ⟨mem_minl.2 ⟨hmem, fun G hG hGS ↦ ?_⟩, card_elt hFne⟩
  have hGcard : G.card < 1 := by
    rw [← card_elt hFne]
    exact Finset.card_lt_card hGS
  have hGempty : G = ∅ := Finset.card_eq_zero.1 (by omega)
  obtain ⟨E, hE, hEJ⟩ := mem_sdiffEdges.1 hG
  rw [hGempty, Finset.sdiff_eq_empty_iff_subset] at hEJ
  exact (mem_indep.1 hJindep).2 E hE hEJ

end Step

/-! ### The switching inequality -/

/-- **Switching.** The weighted number of pairs `(X, F)` with `X` independent in `𝓚` and `F` a
`t`-element member of `refn X 𝓚 𝓖'` is at most `(q/p)^(t-1)` times the number of sets of at most
`k - t` vertices of `C`, times the weighted number of singleton edges arising after one round.

The injection witnessing the bound is made explicit. -/
theorem switching {C : Finset α} {𝓚 𝓖' : Finset (Finset α)} {k t : ℕ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 ≤ q)
    (h𝓚C : ∀ E ∈ 𝓚, E ⊆ C) (h𝓖'𝓚 : 𝓖' ⊆ 𝓚) (hk : ∀ E ∈ 𝓖', E.card ≤ k) (ht : 1 ≤ t) :
    p ^ (t - 1) *
        ∑ X ∈ indep C 𝓚, wgt p C X * (q ^ t * ({F ∈ refn X 𝓚 𝓖' | F.card = t}).card)
      ≤ q ^ (t - 1) * (({T ∈ C.powerset | T.card ≤ k - t}).card : ℝ) *
          ∑ J ∈ indep C 𝓚, wgt p C J * (q * (one (nextK J 𝓚)).card) := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set 𝓕 : Finset α → Finset (Finset α) := fun X ↦ {F ∈ refn X 𝓚 𝓖' | F.card = s + 1} with h𝓕
  set 𝓓 : Finset (Finset α) := {T ∈ C.powerset | T.card ≤ k - (s + 1)} with h𝓓
  set 𝓛 : Finset ((_ : Finset α) × Finset α) := (indep C 𝓚).sigma 𝓕 with h𝓛
  set 𝓠 : Finset ((_ : Finset α) × Finset α) :=
    (indep C 𝓚).sigma (fun J ↦ one (nextK J 𝓚)) with h𝓠
  set b : ((_ : Finset α) × Finset α) × Finset α → ℝ :=
    fun y ↦ q ^ s * (wgt p C y.1.1 * q) with hb
  set φ : ((_ : Finset α) × Finset α) → (((_ : Finset α) × Finset α) × Finset α) :=
    fun z ↦ (⟨(z.1 ∪ z.2) \ elt z.2, elt z.2⟩, gpick z.1 z.2 𝓖' \ z.2) with hφ
  -- unpack membership in `𝓛`
  have hmem𝓛 : ∀ z ∈ 𝓛, z.1 ∈ indep C 𝓚 ∧ z.2 ∈ refn z.1 𝓚 𝓖' ∧ z.2.card = s + 1 := by
    rintro ⟨X, F⟩ hz
    obtain ⟨hX, hF⟩ := Finset.mem_sigma.1 hz
    obtain ⟨hF, hFt⟩ := Finset.mem_filter.1 hF
    exact ⟨hX, hF, hFt⟩
  have hFne : ∀ z ∈ 𝓛, z.2.Nonempty := by
    intro z hz
    exact Finset.card_pos.1 (by rw [(hmem𝓛 z hz).2.2]; omega)
  -- the image of `φ` lands in `𝓠 ×ˢ 𝓓`
  have hmaps : ∀ z ∈ 𝓛, φ z ∈ 𝓠 ×ˢ 𝓓 := by
    intro z hz
    obtain ⟨hX, hF, hFt⟩ := hmem𝓛 z hz
    have hne := hFne z hz
    refine Finset.mem_product.2 ⟨Finset.mem_sigma.2 ⟨?_, ?_⟩, ?_⟩
    · exact sdiff_elt_mem_indep h𝓚C hX (refn_subset hF) hne
    · exact elt_mem_one_nextK h𝓚C hX (refn_subset hF) hne
    · obtain ⟨hE'𝓖', hFF', -⟩ := gpick_spec (exists_gpick hF)
      have hFE' : z.2 ⊆ gpick z.1 z.2 𝓖' := hFF'.trans Finset.sdiff_subset
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩
      · exact Finset.sdiff_subset.trans (h𝓚C _ (h𝓖'𝓚 hE'𝓖'))
      · rw [Finset.card_sdiff_of_subset hFE', hFt]
        exact Nat.sub_le_sub_right (hk _ hE'𝓖') (s + 1)
  -- `φ` is injective on `𝓛`
  have hinj : ∀ z ∈ 𝓛, ∀ z' ∈ 𝓛, φ z = φ z' → z = z' := by
    intro z hz z' hz' heq
    obtain ⟨hX, hF, -⟩ := hmem𝓛 z hz
    obtain ⟨hX', hF', -⟩ := hmem𝓛 z' hz'
    simp only [hφ, Prod.mk.injEq, Sigma.mk.injEq] at heq
    obtain ⟨⟨hJ, hS⟩, hD⟩ := heq
    have hSsub : elt z.2 ⊆ z.1 ∪ z.2 := (elt_subset z.2).trans Finset.subset_union_right
    have hSsub' : elt z'.2 ⊆ z'.1 ∪ z'.2 := (elt_subset z'.2).trans Finset.subset_union_right
    have hZ : z.1 ∪ z.2 = z'.1 ∪ z'.2 := by
      rw [← Finset.sdiff_union_of_subset hSsub, ← Finset.sdiff_union_of_subset hSsub',
        (hJ : (z.1 ∪ z.2) \ elt z.2 = (z'.1 ∪ z'.2) \ elt z'.2),
        (eq_of_heq hS : elt z.2 = elt z'.2)]
    have hFeq : z.2 = z'.2 := by
      rw [← decode_eq hF, ← decode_eq hF', hZ, hD]
    have hXeq : z.1 = z'.1 := by
      have hdisj : Disjoint z.2 z.1 := nextK_disjoint (refn_subset hF)
      have hdisj' : Disjoint z'.2 z'.1 := nextK_disjoint (refn_subset hF')
      have h1 : (z.1 ∪ z.2) \ z.2 = z.1 := by
        rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hdisj.symm]
      have h2 : (z'.1 ∪ z'.2) \ z'.2 = z'.1 := by
        rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hdisj'.symm]
      rw [← h1, ← h2, hZ, hFeq]
    exact Sigma.ext hXeq (by rw [hFeq])
  -- the pointwise weight comparison
  have hpt : ∀ z ∈ 𝓛, p ^ s * (wgt p C z.1 * q ^ (s + 1)) ≤ b (φ z) := by
    intro z hz
    obtain ⟨hX, hF, hFt⟩ := hmem𝓛 z hz
    have hne := hFne z hz
    set X := z.1
    set F := z.2
    set S := elt F with hS
    set J := (X ∪ F) \ S with hJ
    have hJeq : J = X ∪ (F \ S) := union_sdiff_elt (refn_subset hF)
    have hdisj : Disjoint F X := nextK_disjoint (refn_subset hF)
    have hFC : F ⊆ C := nextK_subset_ground h𝓚C (refn_subset hF)
    have hXC : X ⊆ C := (mem_indep.1 hX).1
    have hcardFS : (F \ S).card = s := by
      rw [Finset.card_sdiff_of_subset (elt_subset F), hFt, card_elt hne]
      omega
    have hdisjXFS : Disjoint X (F \ S) := hdisj.symm.mono_right Finset.sdiff_subset
    have hcardJ : J.card = X.card + s := by
      rw [hJeq, Finset.card_union_of_disjoint hdisjXFS, hcardFS]
    have hFSsub : F \ S ⊆ C \ X := by
      intro x hx
      obtain ⟨hxF, -⟩ := Finset.mem_sdiff.1 hx
      exact Finset.mem_sdiff.2 ⟨hFC hxF, fun hxX ↦ Finset.disjoint_left.1 hdisj hxF hxX⟩
    have hCJ : C \ J = (C \ X) \ (F \ S) := by
      rw [hJeq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hcardCJ : (C \ J).card + s = (C \ X).card := by
      have hle : s ≤ (C \ X).card := by
        rw [← hcardFS]
        exact Finset.card_le_card hFSsub
      rw [hCJ, Finset.card_sdiff_of_subset hFSsub, hcardFS]
      omega
    have hkey : p ^ s * (wgt p C X * q ^ (s + 1)) = q ^ s * (wgt p C J * q) * (1 - p) ^ s := by
      simp only [wgt]
      rw [hcardJ, ← hcardCJ]
      ring
    have hbφ : b (φ z) = q ^ s * (wgt p C J * q) := rfl
    rw [hkey, hbφ]
    refine mul_le_of_le_one_right ?_ ?_
    · have : (0 : ℝ) ≤ wgt p C J := wgt_nonneg hp₀.le hp₁.le _ _
      positivity
    · exact pow_le_one₀ (by linarith) (by linarith)
  -- rewrite both sides as sums over the sigma index sets
  have hL : ∑ X ∈ indep C 𝓚, wgt p C X * (q ^ (s + 1) * ((𝓕 X).card : ℝ))
      = ∑ z ∈ 𝓛, wgt p C z.1 * q ^ (s + 1) := by
    rw [h𝓛, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hR : ∑ J ∈ indep C 𝓚, wgt p C J * (q * ((one (nextK J 𝓚)).card : ℝ))
      = ∑ z ∈ 𝓠, wgt p C z.1 * q := by
    rw [h𝓠, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hnn : ∀ y ∈ 𝓠 ×ˢ 𝓓, y ∉ 𝓛.image φ → 0 ≤ b y := by
    intro y _ _
    have : (0 : ℝ) ≤ wgt p C y.1.1 := wgt_nonneg hp₀.le hp₁.le _ _
    have hs : (0 : ℝ) ≤ q ^ s := pow_nonneg hq₀ s
    positivity
  have hsubimg : 𝓛.image φ ⊆ 𝓠 ×ˢ 𝓓 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact hmaps z hz
  have hprod : ∑ y ∈ 𝓠 ×ˢ 𝓓, b y
      = q ^ s * (𝓓.card : ℝ) * ∑ z ∈ 𝓠, wgt p C z.1 * q := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hbz : ∀ y, b y = q ^ s * (wgt p C y.1.1 * q) := fun _ ↦ rfl
    simp only [hbz]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  calc p ^ s * ∑ X ∈ indep C 𝓚, wgt p C X * (q ^ (s + 1) * ((𝓕 X).card : ℝ))
      = ∑ z ∈ 𝓛, p ^ s * (wgt p C z.1 * q ^ (s + 1)) := by rw [hL, Finset.mul_sum]
    _ ≤ ∑ z ∈ 𝓛, b (φ z) := Finset.sum_le_sum hpt
    _ = ∑ y ∈ 𝓛.image φ, b y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ 𝓠 ×ˢ 𝓓, b y := Finset.sum_le_sum_of_subset_of_nonneg hsubimg hnn
    _ = q ^ s * (𝓓.card : ℝ) *
          ∑ J ∈ indep C 𝓚, wgt p C J * (q * ((one (nextK J 𝓚)).card : ℝ)) := by
        rw [hprod, hR]

end HypergraphContainers.Sprinkle
