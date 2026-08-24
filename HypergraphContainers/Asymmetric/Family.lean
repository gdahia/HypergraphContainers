/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Main
import HypergraphContainers.Container

/-!
# The asymmetric container lemma, through the container family interface

`AsymmetricContainers.exists_asymmetric_containers` states its conclusion as a conjunction of
seven properties of an explicit triple `(𝓢, g, f)`. Four of those seven conjuncts are exactly the
fields of `HypergraphContainers.ContainerFamily`, re-inlined. This file records the same theorem
in packaged form, as `HypergraphContainers.ContainerFamily` for the family of *traces* of the
independent sets on the vertex classes.

The objects of the family are not the independent sets themselves but their traces
`(fun i ↦ I ∩ V i, I ∩ Vₗ)`, elements of the product preorder on
`(Fin n → Finset α) × Finset α`, whose order is componentwise, pointwise inclusion. This is the
type in which the fingerprints and the containers of the asymmetric lemma already live, and in
it the two containment conjuncts of the lemma read literally as the sandwich
`fingerprint ≤ object ≤ container`.

## Main definitions

* `AsymmetricContainers.traces` : the traces of a set of vertices on the classes.
* `AsymmetricContainers.join` : the set of vertices recovered from a tuple of traces; it is
  inverse to `traces` on the subsets of the vertex set (`AsymmetricContainers.join_traces`) and on
  the tuples that respect the classes (`AsymmetricContainers.traces_join`).
* `AsymmetricContainers.objects` : the traces of the independent sets, the family of objects
  described by the container family.

## Main results

* `AsymmetricContainers.exists_asymmetric_containerFamily` : the asymmetric container lemma,
  stated as a `HypergraphContainers.ContainerFamily` on `objects` together with
  `FingerprintsSatisfy` and `ContainersSatisfy`.
* `AsymmetricContainers.exists_asymmetric_containerFamily_finset` : the same, transported along
  `HypergraphContainers.ContainerFamily.comap` to a container family for the independent sets
  themselves, ordered by inclusion.

## Implementation notes

Two of the seven conjuncts of `AsymmetricContainers.exists_asymmetric_containers` — the *ordered*
shrink and the last-class shrink — relate a fingerprint to *its own* container, so neither
`FingerprintsSatisfy` (which quantifies over a fingerprint alone) nor `ContainersSatisfy` (which
quantifies over a container alone) can express them. They stay as extra conjuncts, phrased
through `𝒞.container`.

The packaged statement does not supersede `AsymmetricContainers.exists_asymmetric_containers`:
`HypergraphContainers.ContainerFamily.fingerprints` is a `Set`, while the applications in
`HypergraphContainers.Asymmetric.Sumset` need the `Finset` of fingerprints and its cardinality.
-/

open Finset HypergraphContainers

namespace AsymmetricContainers

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-! ### Traces on the vertex classes -/

/-- The traces of a set of vertices on the classes: its intersections with the early classes,
together with its intersection with the last class. -/
def traces (C : Classes α n) (I : Finset α) : (Fin n → Finset α) × Finset α :=
  (fun i => I ∩ C.V i, I ∩ C.Vl)

@[simp]
lemma traces_fst (C : Classes α n) (I : Finset α) (i : Fin n) :
    (traces C I).1 i = I ∩ C.V i := rfl

@[simp]
lemma traces_snd (C : Classes α n) (I : Finset α) : (traces C I).2 = I ∩ C.Vl := rfl

/-- The set of vertices recovered from a tuple of traces: the union of all the components. -/
def join (X : (Fin n → Finset α) × Finset α) : Finset α := (univ.biUnion X.1) ∪ X.2

@[simp]
lemma mem_join {X : (Fin n → Finset α) × Finset α} {v : α} :
    v ∈ join X ↔ (∃ i, v ∈ X.1 i) ∨ v ∈ X.2 := by
  simp [join]

omit [DecidableEq α] in
/-- The order on tuples of traces is componentwise, pointwise inclusion. -/
lemma pair_le_iff {X Y : (Fin n → Finset α) × Finset α} :
    X ≤ Y ↔ (∀ i, X.1 i ⊆ Y.1 i) ∧ X.2 ⊆ Y.2 := Iff.rfl

lemma traces_mono (C : Classes α n) {I J : Finset α} (h : I ⊆ J) : traces C I ≤ traces C J :=
  pair_le_iff.2 ⟨fun _ => inter_subset_inter h Subset.rfl, inter_subset_inter h Subset.rfl⟩

lemma join_mono : Monotone (join (α := α) (n := n)) := by
  intro X Y h v hv
  rw [mem_join] at hv ⊢
  exact hv.imp (fun ⟨i, hi⟩ => ⟨i, (pair_le_iff.1 h).1 i hi⟩) fun hi => (pair_le_iff.1 h).2 hi

/-- A subset of the vertex set is recovered from its traces. -/
lemma join_traces {C : Classes α n} {I : Finset α} (hI : I ⊆ C.all) : join (traces C I) = I := by
  ext v
  rw [mem_join]
  refine ⟨?_, fun hv => ?_⟩
  · rintro (⟨i, hi⟩ | hi)
    · exact (mem_inter.1 hi).1
    · exact (mem_inter.1 hi).1
  · rcases mem_union.1 (hI hv) with h | h
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
      exact Or.inl ⟨i, mem_inter.2 ⟨hv, hi⟩⟩
    · exact Or.inr (mem_inter.2 ⟨hv, h⟩)

/-- A tuple whose components respect the classes is recovered from the set it joins to. -/
lemma traces_join {C : Classes α n} {X : (Fin n → Finset α) × Finset α}
    (hV : ∀ i, X.1 i ⊆ C.V i) (hl : X.2 ⊆ C.Vl) : traces C (join X) = X := by
  refine Prod.ext (funext fun i => ?_) ?_
  · ext v
    simp only [traces_fst, mem_inter, mem_join]
    refine ⟨fun ⟨hv, hvi⟩ => ?_, fun hv => ⟨Or.inl ⟨i, hv⟩, hV i hv⟩⟩
    rcases hv with ⟨j, hj⟩ | hj
    · by_cases hij : j = i
      · exact hij ▸ hj
      · exact absurd hvi (disjoint_left.1 (C.disjoint_V j i hij) (hV j hj))
    · exact absurd (hl hj) (disjoint_left.1 (C.disjoint_Vl i) hvi)
  · ext v
    simp only [traces_snd, mem_inter, mem_join]
    refine ⟨fun ⟨hv, hvl⟩ => ?_, fun hv => ⟨Or.inr hv, hl hv⟩⟩
    rcases hv with ⟨j, hj⟩ | hj
    · exact absurd hvl (disjoint_left.1 (C.disjoint_Vl j) (hV j hj))
    · exact hj

/-- A tuple whose components respect the classes joins to a subset of the vertex set. -/
lemma join_subset_all {C : Classes α n} {X : (Fin n → Finset α) × Finset α}
    (hV : ∀ i, X.1 i ⊆ C.V i) (hl : X.2 ⊆ C.Vl) : join X ⊆ C.all := by
  intro v hv
  rw [mem_join] at hv
  rw [Classes.all, mem_union]
  exact hv.imp (fun ⟨i, hi⟩ => mem_biUnion.2 ⟨i, mem_univ i, hV i hi⟩) fun hi => hl hi

/-- The trace on an early class of the set joined from a tuple that respects the classes. -/
lemma inter_V_join {C : Classes α n} {X : (Fin n → Finset α) × Finset α}
    (hV : ∀ i, X.1 i ⊆ C.V i) (hl : X.2 ⊆ C.Vl) (i : Fin n) : join X ∩ C.V i = X.1 i :=
  congrFun (congrArg Prod.fst (traces_join hV hl)) i

/-- The trace on the last class of the set joined from a tuple that respects the classes. -/
lemma inter_Vl_join {C : Classes α n} {X : (Fin n → Finset α) × Finset α}
    (hV : ∀ i, X.1 i ⊆ C.V i) (hl : X.2 ⊆ C.Vl) : join X ∩ C.Vl = X.2 :=
  congrArg Prod.snd (traces_join hV hl)

/-- The objects described by the asymmetric container family: the traces of the independent sets
that miss at most `m` vertices of the last class. -/
def objects (C : Classes α n) (𝓗 : Finset (Finset α)) (m : ℕ) :
    Set ((Fin n → Finset α) × Finset α) :=
  traces C '' ↑(indepSets C 𝓗 m)

lemma traces_mem_objects {C : Classes α n} {𝓗 : Finset (Finset α)} {m : ℕ} {I : Finset α}
    (hI : I ∈ indepSets C 𝓗 m) : traces C I ∈ objects C 𝓗 m := ⟨I, hI, rfl⟩

/-! ### The container family -/

/-- **The multipartite asymmetric container lemma**, packaged as a container family.

This is `AsymmetricContainers.exists_asymmetric_containers` restated through
`HypergraphContainers.ContainerFamily`: the traces of the independent sets missing at most `m`
vertices of the last class admit a container family whose fingerprints are small — at most `b`
vertices in each early class and at most `r₀ b` in the last one — and whose containers shrink
either an early class by a proportion `δ` or the last class by `δ q` vertices.

The sandwich `fingerprint ≤ object ≤ container`, which is a field of
`HypergraphContainers.ContainerFamily`, is here exactly the pair of containments
`(g I).1 i ⊆ I ∩ V i ⊆ (f (g I)).1 i` of the unpackaged statement, because the order on
`(Fin n → Finset α) × Finset α` is componentwise, pointwise inclusion; see
`AsymmetricContainers.pair_le_iff`.

The last two conjuncts are the two properties of the unpackaged statement that relate a
fingerprint to *its own* container — a class `Vᵢ` can carry a fingerprint vertex only if the
shrink happens at a class of index at least `i`, and a fingerprint vertex in the last class forces
the shrink to happen there — which neither `FingerprintsSatisfy` nor `ContainersSatisfy` can
express. -/
theorem exists_asymmetric_containerFamily {r₀ : ℕ} (C : Classes α n) (hr₀ : 1 ≤ r₀)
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
    ∃ 𝒞 : ContainerFamily (objects C 𝓗 m),
      𝒞.FingerprintsSatisfy (fun S => (∀ i, S.1 i ⊆ C.V i ∧ (S.1 i).card ≤ b) ∧
        S.2 ⊆ C.Vl ∧ S.2.card ≤ r₀ * b) ∧
      𝒞.ContainersSatisfy (fun X => (∀ i, X.1 i ⊆ C.V i) ∧ X.2 ⊆ C.Vl ∧
        ((∃ i, ((X.1 i).card : ℝ) ≤ (1 - shrinkConst n r₀ R) * (C.V i).card) ∨
          ((X.2.card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q))) ∧
      (∀ S ∈ 𝒞.fingerprints, ∀ i, (S.1 i).Nonempty →
        (∃ j, i ≤ j ∧
            (((𝒞.container S).1 j).card : ℝ) ≤ (1 - shrinkConst n r₀ R) * (C.V j).card) ∨
          (((𝒞.container S).2.card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q)) ∧
      (∀ S ∈ 𝒞.fingerprints, S.2.Nonempty →
        (((𝒞.container S).2.card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q)) := by
  obtain ⟨𝓢, g, f, hsmall, hmem, hfsub, hsand, hshrink, hord, hlastshrink⟩ :=
    exists_asymmetric_containers C hr₀ h𝓗 hsub hthin hlast hR hb hbV hbm hq hqm hdeg
  have hjoin : ∀ I ∈ indepSets C 𝓗 m, join (traces C I) = I :=
    fun _ hI => join_traces (mem_indepSets.1 hI).1
  refine ⟨{ fingerprints := ↑𝓢
            fingerprint := fun X => g (join X)
            container := f
            fingerprint_mem := ?_
            fingerprint_le := ?_
            le_container := ?_ }, ?_, ?_, hord, hlastshrink⟩
  · rintro _ ⟨I, hI, rfl⟩
    rw [hjoin I hI]
    exact hmem I hI
  · rintro _ ⟨I, hI, rfl⟩
    rw [hjoin I hI]
    exact pair_le_iff.2 ⟨fun i => ((hsand I hI).1 i).1, (hsand I hI).2.1⟩
  · rintro _ ⟨I, hI, rfl⟩
    rw [hjoin I hI]
    exact pair_le_iff.2 ⟨fun i => ((hsand I hI).1 i).2, (hsand I hI).2.2⟩
  · exact hsmall
  · exact ContainerFamily.ContainersSatisfy.of_forall_fingerprints fun S hS =>
      ⟨(hfsub S hS).1, (hfsub S hS).2, hshrink S hS⟩

/-- **The multipartite asymmetric container lemma** for the independent sets themselves, ordered
by inclusion.

This is `AsymmetricContainers.exists_asymmetric_containerFamily` transported along
`HypergraphContainers.ContainerFamily.comap`, taking each tuple of traces to the set of vertices
it joins to. The objects are now the independent sets missing at most `m` vertices of the last
class, the order is inclusion, and the sizes of the fingerprints and the shrink of the containers
are measured class by class. -/
theorem exists_asymmetric_containerFamily_finset {r₀ : ℕ} (C : Classes α n) (hr₀ : 1 ≤ r₀)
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
    ∃ 𝒞 : ContainerFamily ↑(indepSets C 𝓗 m),
      𝒞.FingerprintsSatisfy (fun T => T ⊆ C.all ∧ (∀ i, (T ∩ C.V i).card ≤ b) ∧
        (T ∩ C.Vl).card ≤ r₀ * b) ∧
      𝒞.ContainersSatisfy (fun A => A ⊆ C.all ∧
        ((∃ i, (((A ∩ C.V i).card : ℝ)) ≤ (1 - shrinkConst n r₀ R) * (C.V i).card) ∨
          (((A ∩ C.Vl).card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q))) := by
  obtain ⟨𝒞, hfing, hcont, -, -⟩ :=
    exists_asymmetric_containerFamily C hr₀ h𝓗 hsub hthin hlast hR hb hbV hbm hq hqm hdeg
  refine ⟨𝒞.comap (φ := traces C) join_mono (fun _ hI => traces_mem_objects hI)
    (fun _ hI => join_traces (mem_indepSets.1 hI).1)
    (fun S hS => traces_join (fun i => (hfing S hS).1 i |>.1) (hfing S hS).2.1), ?_, ?_⟩
  · refine ContainerFamily.comap_fingerprintsSatisfy fun S hS => ?_
    obtain ⟨h1, h2, h3⟩ := hfing S hS
    refine ⟨join_subset_all (fun i => (h1 i).1) h2, fun i => ?_, ?_⟩
    · rw [inter_V_join (fun i => (h1 i).1) h2 i]; exact (h1 i).2
    · rw [inter_Vl_join (fun i => (h1 i).1) h2]; exact h3
  · refine ContainerFamily.comap_containersSatisfy fun X hX => ?_
    obtain ⟨h1, h2, h3⟩ := hcont X hX
    refine ⟨join_subset_all h1 h2, ?_⟩
    rcases h3 with ⟨i, hi⟩ | hi
    · exact Or.inl ⟨i, by rw [inter_V_join h1 h2 i]; exact hi⟩
    · exact Or.inr (by rw [inter_Vl_join h1 h2]; exact hi)

end AsymmetricContainers
