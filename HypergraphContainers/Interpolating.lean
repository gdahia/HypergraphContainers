/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Container.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Interpolating.Algorithm
import HypergraphContainers.Probability.Distributions.SetBernoulli

/-!
# The interpolating hypergraph container lemma

This file proves the container lemma of Campos and Samotij, *Towards an optimal hypergraph
container lemma*, Combinatorica 46, article 24 (2026), that interpolates between their cover
container lemma (Theorem A) and their hardcore container lemma (Theorem B). The independent sets of
a hypergraph `H` with a finite vertex set have fingerprints `S` with `δ * #S ≤ p * #V(H)` whose
containers `C` carry a hypergraph `G` on `C \ S`, all of whose edges have at least two vertices,
that covers `H[C]` and satisfies `ℙ(L ⊆ W_p | W_p ∈ ℐ(G)) ≥ (1 - δ) ^ #L * p ^ #L` for every
independent set `L` of `G`, where `W_p` is the `p`-random subset of `C \ S`.

For a hypergraph on a countable type the probabilities are those of `setBer(C \ S, p)`. For an
arbitrary type they are written as finite sums, and the statement follows from the countable case
applied to the hypergraph `H.comap (↑)` on the subtype `V(H)`.

## Main statements

* `Hypergraph.exists_containers_interpolating`: Theorem E for a hypergraph on a countable type.
* `Hypergraph.exists_fingerprints_containers_interpolating`: Theorem E for a hypergraph on any type,
  stated with Mathlib's `Hypergraph` API and independent sets alone.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Hypergraph

variable {α β : Type*}

/-- The output of the algorithm with the fingerprint bound `δ * #S ≤ p * #V(H)` of Campos and
Samotij, which follows from the bound `δ * #S ≤ p * (#(V(H) \ C) + δ * #C)`. -/
private lemma exists_fingerprints_containers_of_countable [Countable α] {H : Hypergraph α}
    (hV : V(H).Finite) {p : unitInterval} {δ : ℝ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ δ * S.ncard ≤ p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ ∀ L, G.IsIndep L →
            (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
              setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J} := by
  obtain ⟨𝒮, g, f, hg, hf⟩ :=
    HypergraphContainers.Interpolating.exists_fingerprints_containers hV hp₀ hpδ hδ
  refine ⟨𝒮, g, f, hg, ?_⟩
  intro S hS
  obtain ⟨hSV, hfV, hcard, hG⟩ := hf S hS
  refine ⟨hSV, hfV, ?_, hG⟩
  grw [hcard, hδ.le, one_mul, ← Nat.cast_add, ncard_sdiff_add_ncard_of_subset hfV hV]
  exact unitInterval.nonneg p

/-- **The interpolating container lemma** (Theorem E) for a hypergraph `H` on a countable type with
a finite vertex set. For `0 < p ≤ δ < 1`, the independent sets of `H` have fingerprints `S` with
`δ * #S ≤ p * #V(H)` whose containers `C` carry a hypergraph `G` on `C \ S`, all of whose edges have
at least two vertices, that covers `H[C]` and for which the `p`-random subset of `C \ S` contains
each independent set `L` of `G` with conditional probability at least `(1 - δ) ^ #L * p ^ #L`, given
that it is independent. -/
theorem exists_containers_interpolating [Countable α] {H : Hypergraph α} (hV : V(H).Finite)
    {p : unitInterval} {δ : ℝ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints, δ * S.ncard ≤ p * V(H).ncard ∧
      ∃ G : Hypergraph α, V(G) = F.container S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
        G.Covers (H.induce (F.container S)) ∧ ∀ L, G.IsIndep L →
          (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
            setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J} :=
  (exists_containerFingerprintFamily_iff fun S C ↦ δ * S.ncard ≤ p * V(H).ncard ∧
    ∃ G : Hypergraph α, V(G) = C \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧ G.Covers (H.induce C) ∧
      ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
        setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J}).2
    (exists_fingerprints_containers_of_countable hV hp₀ hpδ hδ)

/-- The conditional probability bound of Theorem E for a hypergraph `G` on a countable type, written
with `setBer`, gives the same bound for the image of `G` under an injective map, written with finite
sums. -/
private lemma le_div_finsum_image [Countable β] {G : Hypergraph β} {φ : β → α}
    (hφ : φ.Injective) (hV : V(G).Finite) (hG : ∅ ∉ E(G)) {p : unitInterval} (hp₁ : (p : ℝ) < 1)
    {δ : ℝ} (h : ∀ L, G.IsIndep L →
      (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
        setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    {L : Set α} (hL : (G.image φ).IsIndep L) :
    (1 - δ) ^ L.ncard * p ^ L.ncard ≤
      (∑ᶠ J ∈ {J | (G.image φ).IsIndep J ∧ L ⊆ J},
        (p : ℝ) ^ J.ncard * (1 - p) ^ (V(G.image φ) \ J).ncard) /
      ∑ᶠ J ∈ {J | (G.image φ).IsIndep J ∧ ∅ ⊆ J},
        (p : ℝ) ^ J.ncard * (1 - p) ^ (V(G.image φ) \ J).ncard := by
  rw [← mem_indepSets, indepSets_image hφ] at hL
  obtain ⟨L, hL, rfl⟩ := hL
  have hnum := finsum_mem_isIndep_image (G := G) hφ L fun a b ↦ (p : ℝ) ^ a * (1 - p) ^ b
  have hden := finsum_mem_isIndep_image (G := G) hφ ∅ fun a b ↦ (p : ℝ) ^ a * (1 - p) ^ b
  have h₀ : {J | G.IsIndep J ∧ ∅ ⊆ J} = G.indepSets := by
    ext
    simp
  rw [image_empty, h₀] at hden
  rw [hnum, hden, ncard_image_of_injective _ hφ,
    ← setBernoulli_real_eq_finsum_pow_of_subset hV (𝓐 := {J | G.IsIndep J ∧ L ⊆ J})
      (fun J hJ ↦ hJ.1.1) p,
    ← setBernoulli_real_eq_finsum_pow_of_subset hV (𝓐 := G.indepSets) (fun J hJ ↦ hJ.1) p,
    le_div_iff₀ ((pow_pos (sub_pos.2 hp₁) _).trans_le
      (one_sub_pow_le_setBernoulli_real_indepSets hV hG p))]
  exact h L hL

/-- **The interpolating container lemma** (Theorem E), stated with Mathlib's `Hypergraph` API and
independent sets alone. Let `H` be a hypergraph with a finite vertex set and let `0 < p ≤ δ < 1`.
There are a family `𝒮` of fingerprints and maps `g` and `f` such that `g I ∈ 𝒮` and
`g I ⊆ I ⊆ f (g I)` for every independent set `I`, and such that every `S ∈ 𝒮` satisfies
`δ * #S ≤ p * #V(H)` and the following. Writing `C = f S`, there is a hypergraph `G` on `C \ S`,
all of whose edges have at least two vertices, that covers `H[C]`, and for every independent set
`L` of `G` the `p`-random subset of `C \ S` contains `L` with conditional probability at least
`(1 - δ) ^ #L * p ^ #L`, given that it is independent in `G`. -/
theorem exists_fingerprints_containers_interpolating {H : Hypergraph α}
    (hV : V(H).Finite) {p δ : ℝ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ δ * S.ncard ≤ p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∀ L ∈ G.indepSets,
            (1 - δ) ^ L.ncard * p ^ L.ncard ≤
              (∑ᶠ J ∈ {J ∈ G.indepSets | L ⊆ J}, p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard) /
                ∑ᶠ J ∈ G.indepSets, p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard := by
  have := hV.to_subtype
  set H' := H.comap ((↑) : V(H) → α)
  have hH : H'.image (↑) = H := image_comap_val H
  have hp₁ : p < 1 := hpδ.trans_lt hδ
  have key := exists_fingerprints_image Subtype.val_injective
    (P := fun S C ↦ δ * S.ncard ≤ p * V(H').ncard ∧
      ∃ G : Hypergraph V(H), V(G) = C \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧ G.Covers (H'.induce C) ∧
        ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard *
          setBer(V(G), ⟨p, hp₀.le, hp₁.le⟩).real G.indepSets ≤
            setBer(V(G), ⟨p, hp₀.le, hp₁.le⟩).real {J ∈ G.indepSets | L ⊆ J})
    (Q := fun S C ↦ δ * S.ncard ≤ p * V(H).ncard ∧
      ∃ G : Hypergraph α, V(G) = C \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
        (∀ e ∈ E(H), e ⊆ C → ∃ e' ∈ E(G), e' ⊆ e) ∧
        ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard ≤
          (∑ᶠ J ∈ {J | G.IsIndep J ∧ L ⊆ J}, p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard) /
            ∑ᶠ J ∈ {J | G.IsIndep J ∧ ∅ ⊆ J}, p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard)
    ?_ (exists_fingerprints_containers_of_countable (H := H') (toFinite _)
      (p := ⟨p, hp₀.le, hp₁.le⟩) hp₀ hpδ hδ)
  · obtain ⟨𝒮, g, f, hg, hf⟩ := key
    rw [hH] at hg hf
    refine ⟨𝒮, g, f, hg, fun S hS ↦ ?_⟩
    obtain ⟨hSV, hfV, hcard, G, hGV, hG2, hGcov, hGprob⟩ := hf S hS
    refine ⟨hSV, hfV, hcard, G, hGV, hG2, hGcov, fun L hL ↦ ?_⟩
    simpa using hGprob L hL
  · intro S C _ _ ⟨hcard, G, hGV, hG2, hGcov, hGprob⟩
    have hVH : V(H).ncard = V(H').ncard := by
      rw [← congrArg (V(·).ncard) hH, Hypergraph.image_vertexSet,
        ncard_image_of_injective _ Subtype.val_injective]
    refine ⟨by rwa [ncard_image_of_injective _ Subtype.val_injective, hVH], G.image (↑), ?_, ?_, ?_,
      fun L hL ↦ ?_⟩
    · rw [Hypergraph.image_vertexSet, hGV, image_sdiff Subtype.val_injective]
    · rintro _ ⟨e, he, rfl⟩
      rw [ncard_image_of_injective _ Subtype.val_injective]
      exact hG2 e he
    · intro e he heC
      have hcov := hGcov.image ((↑) : V(H) → α)
      rw [image_induce Subtype.val_injective, hH] at hcov
      exact hcov e ⟨he, heC⟩
    · exact le_div_finsum_image Subtype.val_injective (hGV ▸ toFinite _)
        (fun h₀ ↦ by simpa using hG2 ∅ h₀) (p := ⟨p, hp₀.le, hp₁.le⟩) hp₁ hGprob hL

end Hypergraph
