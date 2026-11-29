/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Container.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli
import HypergraphContainers.Sprinkle.Cover
import HypergraphContainers.Sprinkle.Switch

/-!
# The cover hypergraph container lemma with logarithmic dependence on the uniformity

This file states the cover container lemma of Campos and Cheng with fingerprints of size
`O(q * log #V * log r * #V / δ)`. The independent sets of an `r`-uniform hypergraph `H` with a
finite vertex set `V` are described by a family `𝒮` of fingerprints and maps `g` and `f` with
`g I ⊆ I ⊆ f (g I)` for every independent set `I`, such that each fingerprint is small and each
container `C = f S` carries a hypergraph of small `q`-weight, with nonempty edges, that covers
`H[C]`.

It is obtained from the interpolating container lemma (Theorem E) of Campos and Samotij by the
sprinkling argument of `HypergraphContainers.Sprinkle`. The fingerprint bound depends
logarithmically on the uniformity `r`, with an additional factor `log #V`, in place of the factor
`r ^ 2` of Theorem A. In exchange, the covers may contain singletons.

## Main statements

* `Hypergraph.exists_containers_cover`: the container lemma.
* `Hypergraph.setBernoulli_real_indepSets_le_exp`: a hypergraph on a countable type all of whose
  covers by nonempty sets are heavy is exponentially unlikely to be independent in the `p`-random
  subset of its vertex set.
* `Hypergraph.exists_fingerprints_containers_cover` and `Hypergraph.finsum_prob_indep_le_exp`: the
  two results stated with Mathlib's `Hypergraph` API alone.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
* M. Campos and J. Cheng, *A hypergraph container lemma with logarithmic dependence on the
  uniformity*.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set HypergraphContainers.Sprinkle

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α}

/-- The fingerprint bound of the sprinkling in terms of logarithms. -/
private lemma mul_roundCount_le (n r : ℕ) {q δ : ℝ} (hq₀ : 0 ≤ q) (hδ₀ : 0 ≤ δ) :
    640 * roundCount n r * q * n / δ ≤ 5000 * q * (1 + Real.log n) * (1 + Real.log r) * n / δ := by
  have hA := one_le_one_add_log n
  have hB := one_le_one_add_log r
  have hqn : 0 ≤ q * n := mul_nonneg hq₀ (Nat.cast_nonneg n)
  refine div_le_div_of_nonneg_right ?_ hδ₀
  nlinarith [mul_le_mul_of_nonneg_right (roundCount_le n r) hqn,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log n)
      (by linarith : (0 : ℝ) ≤ 1 + Real.log r)) hqn]

/-- **The cover hypergraph container lemma with logarithmic dependence on the uniformity.**

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`, and let `0 < q < δ < 1 / 2`.
There are a family `𝒮` of fingerprints and maps `g` and `f` such that `g I ∈ 𝒮` and
`g I ⊆ I ⊆ f (g I)` for every independent set `I`, every `S ∈ 𝒮` has at most
`5000 * q * (1 + log #V) * (1 + log r) * #V / δ` elements, and the container `C = f S` carries a
hypergraph `G` on `C` with nonempty edges that covers `H[C]` and has `q`-weight at most
`δ * q * #C`.

The requirement that the edges of `G` be nonempty is what makes the last item non-trivial: the
hypergraph whose only edge is `∅` covers everything with `q`-weight `1`. -/
theorem exists_containers_cover (hV : V(H).Finite) {r : ℕ} (hH : H.IsUniform r) {q δ : ℝ}
    (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      S.ncard ≤ 5000 * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard / δ ∧
      ∃ G : Hypergraph α, V(G) = F.container S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
        G.Covers (H.induce (F.container S)) ∧ G.weight q ≤ δ * q * (F.container S).ncard := by
  have := hV.to_subtype
  rw [exists_containerFingerprintFamily_iff (P := fun S C ↦
    S.ncard ≤ 5000 * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard / δ ∧
      ∃ G : Hypergraph α, V(G) = C ∧ (∀ e ∈ E(G), e.Nonempty) ∧ G.Covers (H.induce C) ∧
        G.weight q ≤ δ * q * C.ncard)]
  refine exists_fingerprints_containers_cover_of_comap (R := Set.Nonempty)
    (fun _ he ↦ he.image _) ?_
  obtain ⟨𝒮, g, f, hg, hf⟩ := exists_fingerprints_containers_cover
    (H := H.comap ((↑) : V(H) → α))
    (toFinite _) (r := r) (fun e he ↦ by
      rw [← ncard_image_of_injective _ Subtype.val_injective, hH _ he]) hq₀ hqδ hδ
  refine ⟨𝒮, g, f, hg, fun S hS ↦ ?_⟩
  obtain ⟨hSV, hfV, hcard, hG⟩ := hf S hS
  rw [ncard_vertexSet_comap_val] at hcard
  exact ⟨hSV, hfV, hcard.trans (mul_roundCount_le _ _ hq₀.le (hq₀.trans hqδ).le), hG⟩

/-- Under the hypothesis on covers of `Hypergraph.setBernoulli_real_indepSets_le_exp`, a set of
vertices `C` with a light cover of `H[C]` misses at least `δ * #V(H)` vertices. -/
private lemma mul_ncard_le_ncard_sdiff (hV : V(H).Finite) {q δ : ℝ} (hq₀ : 0 < q) (hδ₀ : 0 ≤ δ)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) → G.Covers H →
      2 * δ * q * V(H).ncard ≤ G.weight q)
    {C : Set α} (hC : C ⊆ V(H)) {G : Hypergraph α} (hGV : V(G) = C)
    (hGne : ∀ e ∈ E(G), e.Nonempty) (hGcov : G.Covers (H.induce C))
    (hGw : G.weight q ≤ δ * q * C.ncard) :
    δ * V(H).ncard ≤ (V(H) \ C).ncard := by
  set K : Hypergraph α := ⟨V(H) \ C, (fun v ↦ {v}) '' (V(H) \ C), by
    rintro _ ⟨v, hv, rfl⟩
    simpa using hv⟩
  have hfin : (V(H) \ C).Finite := hV.subset sdiff_subset
  have hKw : K.weight q = q * (V(H) \ C).ncard := by
    rw [weight, finsum_mem_image (singleton_injective.injOn)]
    simp_rw [ncard_singleton, pow_one]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul,
      ncard_eq_toFinset_card _ hfin, mul_comm]
  have hKcov : (G ⊔ K).Covers H := by
    intro e he
    by_cases heC : e ⊆ C
    · obtain ⟨f, hf, hfe⟩ := hGcov e ⟨he, heC⟩
      exact ⟨f, .inl hf, hfe⟩
    · obtain ⟨v, hve, hvC⟩ := not_subset.1 heC
      exact ⟨{v}, .inr ⟨v, ⟨subset_vertexSet_of_mem_edgeSet he hve, hvC⟩, rfl⟩,
        singleton_subset_iff.2 hve⟩
  have h := hcov (G ⊔ K) (union_subset (by rwa [hGV]) sdiff_subset)
    (by rintro e (he | ⟨v, -, rfl⟩); exacts [hGne e he, singleton_nonempty v]) hKcov
  grw [weight_sup_le (finite_edgeSet (by rw [hGV]; exact hV.subset hC)) (hfin.image _) hq₀.le,
    hGw, hKw, ncard_le_ncard hC hV] at h
  exact le_of_mul_le_mul_left (by linarith : q * (δ * V(H).ncard) ≤ q * (V(H) \ C).ncard) hq₀

variable [Countable α]

/-- **The union bound over the containers.** If every independent set lies in a container `f S`
with `S` in a finite family `𝒮`, and every container misses at least `c` vertices, then the
`p`-random subset of `V(H)` is independent with probability at most `#𝒮 * exp (-(p * c))`. -/
private lemma setBernoulli_real_indepSets_le_ncard_mul (hV : V(H).Finite) (p : unitInterval)
    {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Finite) {g f : Set α → Set α}
    (hg : ∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ I ⊆ f (g I)) {c : ℝ}
    (hf : ∀ S ∈ 𝒮, f S ⊆ V(H) ∧ c ≤ (V(H) \ f S).ncard) :
    setBer(V(H), p).real H.indepSets ≤ 𝒮.ncard * Real.exp (-(p * c)) := by
  have hterm : ∀ S ∈ h𝒮.toFinset, setBer(V(H), p).real {J | J ⊆ f S} ≤ Real.exp (-(p * c)) := by
    intro S hS
    obtain ⟨hfV, hc⟩ := hf S (h𝒮.mem_toFinset.1 hS)
    rw [setBernoulli_real_setOf_subset hV hfV p]
    have := mul_le_mul_of_nonneg_left hc (unitInterval.nonneg p)
    grw [Real.one_sub_le_exp_neg]
    · rw [← Real.exp_nat_mul, Real.exp_le_exp]
      linarith
    · exact sub_nonneg.2 (unitInterval.le_one p)
  calc setBer(V(H), p).real H.indepSets
      ≤ setBer(V(H), p).real (⋃ S ∈ h𝒮.toFinset, {J | J ⊆ f S}) :=
        measureReal_mono (fun I hI ↦ mem_iUnion₂.2 ⟨g I, h𝒮.mem_toFinset.2 (hg I hI).1,
          (hg I hI).2⟩) (measure_ne_top _ _)
    _ ≤ ∑ S ∈ h𝒮.toFinset, setBer(V(H), p).real {J | J ⊆ f S} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ h𝒮.toFinset, Real.exp (-(p * c)) := Finset.sum_le_sum hterm
    _ = 𝒮.ncard * Real.exp (-(p * c)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card _ h𝒮]

/-- **A hypergraph with no light cover is rarely independent.**

Let `H` be a hypergraph on a countable type with a finite vertex set `V` whose edges have at most
`r` vertices, let `0 < q < δ < 1 / 2` and `p ∈ [0, 1]`, and suppose that

* every hypergraph on `V` with nonempty edges covering `H` has `q`-weight at least
  `2 * δ * q * #V`, and
* `10000 * q * (1 + log #V) ^ 2 * (1 + log r) ≤ p * δ ^ 2`.

Then the `p`-random subset of `V` is independent with probability at most `exp (-(δ * p * #V / 2))`.

The polylogarithmic factor in the second condition is the fingerprint size of
`Hypergraph.exists_containers_cover`: the fingerprints are so few that the union bound over them
survives the factor `exp (-(δ * p * #V))` coming from the `δ * #V` vertices that every container
misses. -/
theorem setBernoulli_real_indepSets_le_exp (hV : V(H).Finite) {r : ℕ}
    (hH : ∀ e ∈ E(H), e.ncard ≤ r) {p : unitInterval} {q δ : ℝ} (hq₀ : 0 < q) (hqδ : q < δ)
    (hδ : δ < 1 / 2) (hq : 10000 * q * (1 + Real.log V(H).ncard) ^ 2 * (1 + Real.log r) ≤ p * δ ^ 2)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) → G.Covers H →
      2 * δ * q * V(H).ncard ≤ G.weight q) :
    setBer(V(H), p).real H.indepSets ≤ Real.exp (-(δ * p * V(H).ncard / 2)) := by
  have hδ₀ : 0 < δ := hq₀.trans hqδ
  obtain ⟨𝒮, g, f, hg, hf⟩ := exists_fingerprints_containers_cover hV hH hq₀ hqδ hδ
  set n := V(H).ncard
  set T := 640 * roundCount n r * q * n / δ with hT
  have hT₀ : 0 ≤ T := by positivity
  have hsub : 𝒮 ⊆ {S | S ⊆ V(H) ∧ S.ncard ≤ ⌊T⌋₊} :=
    fun S hS ↦ ⟨(hf S hS).1, Nat.le_floor (hf S hS).2.2.1⟩
  have hcount : (𝒮.ncard : ℝ) ≤ (n + 1) ^ ⌊T⌋₊ := by
    exact_mod_cast (ncard_le_ncard hsub (hV.finite_subsets.subset fun _ hS ↦ hS.1)).trans
      (ncard_setOf_subset_ncard_le_le hV _)
  have hlog : (⌊T⌋₊ : ℝ) * Real.log (n + 1) ≤ p * δ * n / 2 := by
    have := one_le_one_add_log n
    have := one_le_one_add_log r
    have hp := unitInterval.nonneg p
    have : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
    grw [Nat.floor_le hT₀, log_succ_le]
    rw [hT]
    grw [mul_roundCount_le n r hq₀.le hδ₀.le]
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ₀]
    nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      mul_nonneg (mul_nonneg hp (sq_nonneg δ)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hmiss : ∀ S ∈ 𝒮, f S ⊆ V(H) ∧ δ * n ≤ (V(H) \ f S).ncard := by
    intro S hS
    obtain ⟨-, hfV, -, G, hGV, hGne, hGcov, hGw⟩ := hf S hS
    exact ⟨hfV, mul_ncard_le_ncard_sdiff hV hq₀ hδ₀.le hcov hfV hGV hGne hGcov hGw⟩
  grw [setBernoulli_real_indepSets_le_ncard_mul hV p
      (hV.finite_subsets.subset fun S hS ↦ (hf S hS).1) (fun I hI ↦ ⟨(hg I hI).1, (hg I hI).2.2⟩)
      hmiss, hcount, ← Real.exp_log (by positivity : (0 : ℝ) < n + 1), ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- `Hypergraph.exists_containers_cover`, stated with Mathlib's `Hypergraph` API alone. -/
theorem exists_fingerprints_containers_cover {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : ∀ e ∈ E(H), e.ncard = r) {q δ : ℝ}
    (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        S.ncard ≤ 5000 * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∑ᶠ e ∈ E(G), q ^ e.ncard ≤ δ * q * (f S).ncard := by
  obtain ⟨F, hF⟩ := exists_containers_cover hV hH hq₀ hqδ hδ
  refine ⟨F.fingerprints, F.fingerprint, F.container, fun I hIV hI ↦
    ⟨F.fingerprint_mem I ⟨hIV, hI⟩, F.sandwich ⟨hIV, hI⟩⟩, fun S hS ↦ ?_⟩
  obtain ⟨hcard, G, hGV, hGne, hGcov, hGw⟩ := hF S hS
  exact ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hcard, G, hGV,
    hGne, fun e he hsub ↦ hGcov e ⟨he, hsub⟩, hGw⟩

/-- `Hypergraph.setBernoulli_real_indepSets_le_exp`, stated with Mathlib's `Hypergraph` API alone
and for hypergraphs on an arbitrary type. -/
theorem finsum_prob_indep_le_exp {α : Type*} {H : Hypergraph α} (hV : V(H).Finite) {r : ℕ}
    (hH : ∀ e ∈ E(H), e.ncard ≤ r) {p q δ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2)
    (hq : 10000 * q * (1 + Real.log V(H).ncard) ^ 2 * (1 + Real.log r) ≤ p * δ ^ 2)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) →
      (∀ e ∈ E(H), ∃ e' ∈ E(G), e' ⊆ e) →
      2 * δ * q * V(H).ncard ≤ ∑ᶠ e ∈ E(G), q ^ e.ncard) :
    ∑ᶠ J ∈ {J : Set α | J ⊆ V(H) ∧ ∀ e ∈ E(H), ¬ e ⊆ J},
        p ^ J.ncard * (1 - p) ^ (V(H) \ J).ncard ≤
      Real.exp (-(δ * p * V(H).ncard / 2)) := by
  have := hV.to_subtype
  set H' := H.comap ((↑) : V(H) → α)
  have hH' : H'.image (↑) = H := image_comap_val H
  have hsum := finsum_mem_isIndep_image (G := H') Subtype.val_injective ∅
    fun a b ↦ p ^ a * (1 - p) ^ b
  have h₀ : {J | H'.IsIndep J ∧ ∅ ⊆ J} = H'.indepSets := by
    ext
    simp
  rw [image_empty, hH', h₀, ← setBernoulli_real_eq_finsum_pow_of_subset (toFinite _)
    (𝓐 := H'.indepSets) (fun J hJ ↦ IsIndep.subset_vertexSet hJ) ⟨p, hp₀.le, hp₁.le⟩] at hsum
  have h₁ : {J | J ⊆ V(H) ∧ ∀ e ∈ E(H), ¬ e ⊆ J} = {J | H.IsIndep J ∧ ∅ ⊆ J} := by
    ext
    simp [IsIndep]
  rw [h₁, hsum, ← ncard_vertexSet_comap_val]
  refine setBernoulli_real_indepSets_le_exp (toFinite _) (r := r) (fun e he ↦ ?_) hq₀ hqδ hδ
    (by rwa [ncard_vertexSet_comap_val]) fun G hGV hGne hGcov ↦ ?_
  · rw [← ncard_image_of_injective _ Subtype.val_injective]
    exact hH _ he
  · have hcov' := hGcov.image ((↑) : V(H) → α)
    rw [hH'] at hcov'
    have h := hcov (G.image (↑)) (by simp) (by rintro _ ⟨e, he, rfl⟩; exact (hGne e he).image _)
      hcov'
    rw [ncard_vertexSet_comap_val, ← weight_image Subtype.val_injective G q]
    exact h

end Hypergraph
