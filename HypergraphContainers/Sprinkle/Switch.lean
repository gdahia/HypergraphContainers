/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Fragment
public import HypergraphContainers.Hypergraph.Weight
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli

/-!
# The switching estimate

This file proves the switching inequality behind the sprinkling argument. It compares the weighted
number of `t`-element minimal fragments produced by one round of sampling with the weighted number
of one-element minimal fragments produced by the same round.

Let `K` be a hypergraph with a finite vertex set and let `K'` be a hypergraph with
`E(K') ⊆ E(K)` whose edges have at most `k` vertices. For an independent set `X` of `K`, the
hypergraph `refinedFragments K K' X` consists of the minimal fragments of `K` with respect to `X`
that lie in a minimal fragment of `K'` with respect to `X`. The theorem
`HypergraphContainers.Sprinkle.switching` bounds the weighted number of pairs `(X, F)` with `F` a
`t`-element edge of `refinedFragments K K' X` by the weighted number of pairs `(J, {u})` with `{u}`
a minimal fragment of `K` with respect to `J`. The cost is a factor `(q / p) ^ (t - 1)` and the
number of sets of at most `k - t` vertices of `K`.

The proof is an injection. It sends `(X, F)` to `((X ∪ F \ {u}, {u}), e \ F)`, where `u` is a vertex
of `F` and `e` is an edge of `K'` such that `e \ X` is a minimal fragment of `K'` containing `F`.
The set `F` is recovered from `X ∪ F` and `e \ F` by
`Hypergraph.sep_eq_of_subset_sdiff_mem_minimalFragments`. Adding the `t - 1` vertices of `F \ {u}`
to `X` multiplies the probability of the sample by `(p / (1 - p)) ^ (t - 1)`.

## Main definitions

* `HypergraphContainers.Sprinkle.refinedFragments K K' X`: the minimal fragments of `K` with respect
  to `X` contained in a minimal fragment of `K'` with respect to `X`.

## Main statements

* `HypergraphContainers.Sprinkle.ncard_setOf_subset_ncard_le_le`: a finite set `s` has at most
  `(#s + 1) ^ j` subsets with at most `j` elements.
* `HypergraphContainers.Sprinkle.switching`: the switching inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*}

/-- The minimal fragments of `K` with respect to `X` that are contained in a minimal fragment of
`K'` with respect to `X`. -/
def refinedFragments (K K' : Hypergraph α) (X : Set α) : Hypergraph α :=
  (K.minimalFragments X).restrict {T | ∃ T' ∈ E(K'.minimalFragments X), T ⊆ T'}

/-! ### Counting small subsets -/

/-- There are at most `(#u + 1) ^ j` subsets of a finset `u` with at most `j` elements. -/
private lemma card_filter_card_le_le (u : Finset α) (j : ℕ) :
    {T ∈ u.powerset | T.card ≤ j}.card ≤ (u.card + 1) ^ j := by
  classical
  have h : {T ∈ u.powerset | T.card ≤ j} = (Finset.range (j + 1)).biUnion u.powersetCard := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hTu, hTj⟩ ↦ ⟨_, by grind, hTu, rfl⟩, fun ⟨_, ha, hTu, hTa⟩ ↦ ⟨hTu, by grind⟩⟩
  grw [h, Finset.card_biUnion_le, add_pow]
  simp only [Finset.card_powersetCard, one_pow, mul_one]
  gcongr with l hl
  exact (Nat.choose_le_pow _ _).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by grind)))

/-- There are at most `(#s + 1) ^ j` subsets of a finite set `s` with at most `j` elements. -/
lemma ncard_setOf_subset_ncard_le_le {s : Set α} (hs : s.Finite) (j : ℕ) :
    {T | T ⊆ s ∧ T.ncard ≤ j}.ncard ≤ (s.ncard + 1) ^ j := by
  classical
  have h : {T | T ⊆ s ∧ T.ncard ≤ j} =
      (↑) '' (↑({T ∈ hs.toFinset.powerset | T.card ≤ j} : Finset (Finset α)) : Set (Finset α)) := by
    ext T
    constructor
    · rintro ⟨hTs, hTj⟩
      refine ⟨(hs.subset hTs).toFinset, ?_, (hs.subset hTs).coe_toFinset⟩
      simpa [← ncard_eq_toFinset_card T (hs.subset hTs)] using ⟨hTs, hTj⟩
    · rintro ⟨T, hT, rfl⟩
      simp_all
  rw [h, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset,
    ncard_eq_toFinset_card s hs]
  exact card_filter_card_le_le _ j

/-! ### Sums over pairs -/

section Pairs

variable {β γ : Type*} {s : Set β} {A : β → Set γ} {P : Set (β × γ)}

private lemma finite_of_forall_mem_iff (hs : s.Finite) (hA : ∀ x, (A x).Finite)
    (hP : ∀ z, z ∈ P ↔ z.1 ∈ s ∧ z.2 ∈ A z.1) : P.Finite := by
  refine (hs.prod (hs.biUnion fun x _ ↦ hA x)).subset ?_
  rintro ⟨x, a⟩ hxa
  obtain ⟨hx, ha⟩ := (hP _).1 hxa
  exact ⟨hx, mem_biUnion hx ha⟩

/-- A sum over `x ∈ s` of `f x * #(A x)` is the sum of `f x` over the pairs `(x, a)` with `x ∈ s`
and `a ∈ A x`. -/
private lemma finsum_mem_mul_ncard (hs : s.Finite) (hA : ∀ x, (A x).Finite)
    (hP : ∀ z, z ∈ P ↔ z.1 ∈ s ∧ z.2 ∈ A z.1) (f : β → ℝ) :
    ∑ᶠ x ∈ s, f x * (A x).ncard = ∑ᶠ z ∈ P, f z.1 := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hs,
    finsum_mem_eq_finite_toFinset_sum _ (finite_of_forall_mem_iff hs hA hP),
    Finset.sum_finset_product _ hs.toFinset (fun x ↦ (hA x).toFinset) (by simp [hP])]
  congr with x
  simp [ncard_eq_toFinset_card _ (hA x), mul_comm]

/-- If `e` maps `s` injectively into a finite set `t`, `g` is nonnegative on `t` and `f ≤ g ∘ e` on
`s`, then the sum of `f` over `s` is at most the sum of `g` over `t`. -/
private lemma finsum_mem_le_finsum_mem_of_injOn {t : Set γ} (ht : t.Finite) {e : β → γ}
    (he : InjOn e s) (hst : MapsTo e s t) {f : β → ℝ} {g : γ → ℝ} (hg : ∀ y ∈ t, 0 ≤ g y)
    (h : ∀ x ∈ s, f x ≤ g (e x)) : ∑ᶠ x ∈ s, f x ≤ ∑ᶠ y ∈ t, g y := by
  classical
  have hs : s.Finite := Finite.of_finite_image (ht.subset hst.image_subset) he
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ ht]
  refine Finset.sum_le_sum_of_injOn e (by rwa [hs.coe_toFinset]) ?_ (by simpa using h)
    (fun y hy _ ↦ hg y (by simpa using hy))
  intro y hy
  simp only [Finset.mem_image, Finite.mem_toFinset] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact hst hx

end Pairs

/-- The one-element edges of `H` are counted by their vertices. -/
private lemma ncard_edgeSet_slice_one (H : Hypergraph α) :
    E(H.slice 1).ncard = {v | {v} ∈ E(H)}.ncard := by
  rw [← ncard_image_of_injective {v | {v} ∈ E(H)} singleton_injective]
  congr 1
  ext e
  simp only [mem_edgeSet_slice, ncard_eq_one, mem_image, mem_ofPred_eq]
  grind

/-! ### Enlarging the sample by part of a minimal fragment -/

variable {K K' : Hypergraph α} {X F : Set α} {u : α}

/-- Adding to `X ⊆ V(K)` all vertices but one of a minimal fragment with respect to `X` gives an
independent set of `K`. -/
private lemma isIndep_union_sdiff_singleton (hX : X ⊆ V(K)) (hF : F ∈ E(K.minimalFragments X))
    (hu : u ∈ F) : K.IsIndep (X ∪ F \ {u}) := by
  refine ⟨union_subset hX (sdiff_subset.trans ((subset_vertexSet_of_mem_edgeSet hF).trans
    sdiff_subset)), fun e he heX ↦ ?_⟩
  have hue := subset_of_mem_minimalFragments hF he (heX.trans (union_subset_union_right X
    sdiff_subset)) hu
  exact disjoint_left.1 (disjoint_of_mem_minimalFragments hF) hu (by simpa using heX hue)

/-- After adding to `X` all vertices but `u` of a minimal fragment `F ∋ u` with respect to `X`, the
set `{u}` is a minimal fragment. -/
private lemma singleton_mem_minimalFragments_union_sdiff (hX : X ⊆ V(K))
    (hF : F ∈ E(K.minimalFragments X)) (hu : u ∈ F) :
    {u} ∈ E(K.minimalFragments (X ∪ F \ {u})) := by
  have hJ := isIndep_union_sdiff_singleton hX hF hu
  obtain ⟨e₀, he₀, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hF
  refine ⟨⟨e₀, he₀, ?_⟩, ?_⟩
  · ext v
    simp only [mem_sdiff, mem_union, mem_singleton_iff] at hu ⊢
    grind
  · rintro _ ⟨e, he, rfl⟩ heu
    rcases subset_singleton_iff_eq.1 heu with h | h
    · exact absurd (sdiff_eq_empty.1 h) (hJ.not_subset he)
    · exact h.ge

/-- Adding to `X` the `#F - 1` vertices of `F \ {u}` multiplies the probability of `X` by
`(p / (1 - p)) ^ (#F - 1)`, which is at least `p ^ (#F - 1)`. -/
private lemma setBernoulli_real_singleton_mul_pow_le [Countable α] (hV : V(K).Finite)
    (hF : F ∈ E(K.minimalFragments X)) (hu : u ∈ F) (p : unitInterval) :
    setBer(V(K), p).real {X} * p ^ (F.ncard - 1) ≤ setBer(V(K), p).real {X ∪ F \ {u}} := by
  have hFV : F ⊆ V(K) := (subset_vertexSet_of_mem_edgeSet hF).trans sdiff_subset
  rw [← ncard_sdiff_singleton_of_mem hu, setBernoulli_real_singleton_mul_pow hV
    (sdiff_subset.trans hFV) ((disjoint_of_mem_minimalFragments hF).mono_left sdiff_subset)]
  exact mul_le_of_le_one_right measureReal_nonneg
    (pow_le_one₀ (unitInterval.one_sub_nonneg p) (unitInterval.one_sub_le_one p))

/-! ### The injection -/

open scoped Classical in
/-- A one-element subset of a nonempty set, and `∅` for the empty set. -/
private noncomputable def elt (F : Set α) : Set α :=
  if h : F.Nonempty then {h.some} else ∅

private lemma elt_subset (F : Set α) : elt F ⊆ F := by
  by_cases h : F.Nonempty
  · simpa [elt, h] using h.some_mem
  · simp [elt, h]

private lemma exists_mem_elt_eq (h : F.Nonempty) : ∃ u ∈ F, elt F = {u} :=
  ⟨h.some, h.some_mem, by simp [elt, h]⟩

open scoped Classical in
/-- An edge `e` of `K'` such that `e \ X` is a minimal fragment of `K'` with respect to `X`
containing `F`, and `∅` if there is none. -/
private noncomputable def edgeOf (K' : Hypergraph α) (X F : Set α) : Set α :=
  if h : ∃ e ∈ E(K'), F ⊆ e \ X ∧ e \ X ∈ E(K'.minimalFragments X) then h.choose else ∅

private lemma edgeOf_spec (hF : F ∈ E(refinedFragments K K' X)) :
    edgeOf K' X F ∈ E(K') ∧ F ⊆ edgeOf K' X F \ X ∧
      edgeOf K' X F \ X ∈ E(K'.minimalFragments X) := by
  obtain ⟨-, T, hT, hFT⟩ := hF
  obtain ⟨e, he, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT
  have h : ∃ e ∈ E(K'), F ⊆ e \ X ∧ e \ X ∈ E(K'.minimalFragments X) := ⟨e, he, hFT, hT⟩
  rw [edgeOf, dite_eq_left h]
  exact h.choose_spec

/-- A member `F` of `refinedFragments K K' X` is determined by `X ∪ F` and `edgeOf K' X F \ F`. -/
private lemma sep_eq_of_mem_refinedFragments (hF : F ∈ E(refinedFragments K K' X)) :
    {x ∈ X ∪ F | x ∉ edgeOf K' X F \ F ∧
      ∀ f ∈ E(K'), f ⊆ X ∪ F ∪ edgeOf K' X F \ F → x ∈ f} = F := by
  obtain ⟨he, hFe, hT⟩ := edgeOf_spec hF
  exact sep_eq_of_subset_sdiff_mem_minimalFragments he hT hFe

/-- The injection `(X, F) ↦ ((X ∪ F \ {u}, {u}), e \ F)`, where `{u} = elt F` and
`e = edgeOf K' X F`. -/
private noncomputable def switch (K' : Hypergraph α) : Set α × Set α → (Set α × Set α) × Set α
  | (X, F) => ((X ∪ F \ elt F, elt F), edgeOf K' X F \ F)

private lemma union_sdiff_elt_union_elt (X F : Set α) : X ∪ F \ elt F ∪ elt F = X ∪ F := by
  rw [union_assoc, sdiff_union_of_subset (elt_subset F)]

/-- The map `switch K'` is injective on the pairs `(X, F)` with `F` an edge of
`refinedFragments K K' X`. -/
private lemma injOn_switch :
    InjOn (switch K') {(X, F) : Set α × Set α | F ∈ E(refinedFragments K K' X)} := by
  rintro ⟨X, F⟩ hF ⟨X', F'⟩ hF' h
  simp only [switch, Prod.mk.injEq] at h
  obtain ⟨⟨hJ, hS⟩, hD⟩ := h
  have hZ : X ∪ F = X' ∪ F' := by
    rw [← union_sdiff_elt_union_elt X F, ← union_sdiff_elt_union_elt X' F', hJ, hS]
  have hFF' : F = F' := by
    rw [← sep_eq_of_mem_refinedFragments hF, ← sep_eq_of_mem_refinedFragments hF', hZ, hD]
  subst hFF'
  rw [← (disjoint_of_mem_minimalFragments hF.1).sdiff_eq_right,
    ← (disjoint_of_mem_minimalFragments hF'.1).sdiff_eq_right, ← union_sdiff_right, hZ,
    union_sdiff_right]

/-- The independent sets `X` of `K` paired with the edges of `refinedFragments K K' X` with `t`
vertices. -/
private def refinedPairs (K K' : Hypergraph α) (t : ℕ) : Set (Set α × Set α) :=
  {(X, F) : Set α × Set α | X ∈ K.indepSets ∧ F ∈ E((refinedFragments K K' X).slice t)}

/-- The independent sets `J` of `K` paired with the one-element minimal fragments of `K` with
respect to `J`. -/
private def singletonPairs (K : Hypergraph α) : Set (Set α × Set α) :=
  {(J, S) : Set α × Set α | J ∈ K.indepSets ∧ S ∈ E((K.minimalFragments J).slice 1)}

/-- The map `switch K'` sends a pair `(X, F)` with `F` a `t`-element edge of
`refinedFragments K K' X` to a pair `(J, {u})` with `{u}` a minimal fragment of `K` with respect to
`J`, together with a set of at most `k - t` vertices of `K`. -/
private lemma mapsTo_switch (hV : V(K).Finite) (hK' : E(K') ⊆ E(K)) {k t : ℕ}
    (hk : ∀ e ∈ E(K'), e.ncard ≤ k) (ht : 1 ≤ t) :
    MapsTo (switch K') (refinedPairs K K' t)
      (singletonPairs K ×ˢ {T | T ⊆ V(K) ∧ T.ncard ≤ k - t}) := by
  rintro ⟨X, F⟩ ⟨hX, hF, hFt : F.ncard = t⟩
  obtain ⟨u, hu, hFu⟩ := exists_mem_elt_eq (nonempty_of_ncard_ne_zero (by grind : F.ncard ≠ 0))
  obtain ⟨he, hFe, -⟩ := edgeOf_spec hF
  have heV : edgeOf K' X F ⊆ V(K) := subset_vertexSet_of_mem_edgeSet (hK' he)
  simp only [switch, hFu]
  refine ⟨⟨isIndep_union_sdiff_singleton hX.1 hF.1 hu,
    singleton_mem_minimalFragments_union_sdiff hX.1 hF.1 hu, ncard_singleton u⟩,
    sdiff_subset.trans heV, ?_⟩
  rw [ncard_sdiff (hFe.trans sdiff_subset) (hV.subset (hFe.trans (sdiff_subset.trans heV))),
    hFt]
  grw [hk _ he]

/-! ### The switching inequality -/

/-- **Switching.** The weighted number of pairs `(X, F)` with `X` independent in `K` and `F` a
`t`-element edge of `refinedFragments K K' X` is at most `(q / p) ^ (t - 1)` times the number of
sets of at most `k - t` vertices of `K`, times the weighted number of one-element minimal fragments
arising after one round. -/
theorem switching [Countable α] {K K' : Hypergraph α} (hV : V(K).Finite) (p : unitInterval)
    {q : ℝ} {k t : ℕ} (hq₀ : 0 ≤ q) (hK' : E(K') ⊆ E(K)) (hk : ∀ e ∈ E(K'), e.ncard ≤ k)
    (ht : 1 ≤ t) :
    p ^ (t - 1) * ∑ᶠ X ∈ K.indepSets,
        setBer(V(K), p).real {X} * (q ^ t * E((refinedFragments K K' X).slice t).ncard) ≤
      q ^ (t - 1) * {T | T ⊆ V(K) ∧ T.ncard ≤ k - t}.ncard *
        ∑ᶠ J ∈ K.indepSets,
          setBer(V(K), p).real {J} * (q * {v | {v} ∈ E(K.minimalFragments J)}.ncard) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by grind⟩
  rw [Nat.add_sub_cancel]
  have hI : K.indepSets.Finite := hV.finite_subsets.subset fun _ hJ ↦ hJ.1
  have hD : {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)}.Finite :=
    hV.finite_subsets.subset fun _ hT ↦ hT.1
  have hQ : (singletonPairs K).Finite :=
    finite_of_forall_mem_iff (A := fun J ↦ E((K.minimalFragments J).slice 1)) hI
      (fun J ↦ finite_edgeSet (hV.subset sdiff_subset)) (fun ⟨J, S⟩ ↦ .rfl)
  calc
    _ = ∑ᶠ X ∈ K.indepSets, q ^ (s + 1) * (setBer(V(K), p).real {X} * p ^ s) *
          E((refinedFragments K K' X).slice (s + 1)).ncard := by
      rw [mul_finsum_mem]
      refine finsum_mem_congr rfl fun X _ ↦ ?_
      ring
    _ = ∑ᶠ z ∈ refinedPairs K K' (s + 1), q ^ (s + 1) * (setBer(V(K), p).real {z.1} * p ^ s) :=
      finsum_mem_mul_ncard hI (fun X ↦ finite_edgeSet (hV.subset sdiff_subset))
        (fun ⟨X, F⟩ ↦ .rfl) _
    _ ≤ ∑ᶠ y ∈ singletonPairs K ×ˢ {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)},
          q ^ (s + 1) * setBer(V(K), p).real {y.1.1} := by
      refine finsum_mem_le_finsum_mem_of_injOn (hQ.prod hD)
        (injOn_switch.mono (s₁ := refinedPairs K K' (s + 1)) fun _ hz ↦ hz.2.1)
        (mapsTo_switch hV hK' hk (by grind))
        (fun _ _ ↦ by positivity) ?_
      rintro ⟨X, F⟩ ⟨-, hF, hFt : F.ncard = s + 1⟩
      obtain ⟨u, hu, hFu⟩ := exists_mem_elt_eq (nonempty_of_ncard_ne_zero (by grind : F.ncard ≠ 0))
      have hw := setBernoulli_real_singleton_mul_pow_le hV hF.1 hu p
      rw [hFt, Nat.add_sub_cancel] at hw
      simp only [switch, hFu]
      gcongr
    _ = ∑ᶠ w ∈ singletonPairs K, q ^ (s + 1) * setBer(V(K), p).real {w.1} *
          {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)}.ncard :=
      (finsum_mem_mul_ncard hQ (fun _ ↦ hD) (fun _ ↦ mem_prod)
        fun w ↦ q ^ (s + 1) * setBer(V(K), p).real {w.1}).symm
    _ = ∑ᶠ J ∈ K.indepSets, q ^ (s + 1) * setBer(V(K), p).real {J} *
          {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)}.ncard * E((K.minimalFragments J).slice 1).ncard :=
      (finsum_mem_mul_ncard (A := fun J ↦ E((K.minimalFragments J).slice 1)) hI
        (fun J ↦ finite_edgeSet (hV.subset sdiff_subset)) (fun ⟨J, S⟩ ↦ .rfl)
        fun J ↦ q ^ (s + 1) * setBer(V(K), p).real {J} *
          {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)}.ncard).symm
    _ = _ := by
      rw [mul_finsum_mem]
      refine finsum_mem_congr rfl fun J _ ↦ ?_
      rw [ncard_edgeSet_slice_one]
      ring

end HypergraphContainers.Sprinkle
