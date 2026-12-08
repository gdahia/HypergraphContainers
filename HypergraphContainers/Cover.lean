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
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The cover hypergraph container lemma with logarithmic dependence on the uniformity

This file states the cover container lemma of Campos and Cheng with fingerprints of size
`O(q * log #V * log r * #V / δ)`. The independent sets of an `r`-bounded hypergraph `H` with a
finite vertex set `V` are described by a family `𝒮` of fingerprints and maps `f` and `g` with
`f I ⊆ I ⊆ g (f I)` for every independent set `I`, such that each fingerprint is small and each
container `C = g S` carries a hypergraph of small `q`-weight, with nonempty edges, that covers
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
  two results stated as in `HypergraphContainersPalomar/Challenge.lean`.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
* [M. Campos and X. Cheng, *Containers meets Park–Pham*,
  arXiv:2612.07914 (2026)](https://arxiv.org/abs/2612.07914), Theorems 1.1 and 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set HypergraphContainers.Sprinkle

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α}

/-- The fingerprint bound of the sprinkling in terms of logarithms. -/
private lemma mul_roundCount_le {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) {q δ : ℝ} (hq₀ : 0 ≤ q)
    (hδ₀ : 0 ≤ δ) :
    640 * roundCount n r * q * n / δ ≤ 2 ^ 14 * q * Real.log n * Real.log r * n / δ := by
  have hqn : 0 ≤ q * n := mul_nonneg hq₀ (Nat.cast_nonneg n)
  refine div_le_div_of_nonneg_right ?_ hδ₀
  nlinarith [mul_le_mul_of_nonneg_right (roundCount_le_mul_log hn hr) hqn,
    mul_nonneg (mul_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg r)) hqn]

/-- **The cover hypergraph container lemma with logarithmic dependence on the uniformity.**

Let `H` be an `r`-bounded hypergraph with a finite vertex set `V`, with `r ≥ 2` and `#V ≥ 2`, and
let `0 < q < δ < 1 / 2`. There are a family `𝒮` of fingerprints and maps `f` and `g` such that
`f I ∈ 𝒮` and `f I ⊆ I ⊆ g (f I)` for every independent set `I`, every `S ∈ 𝒮` has at most
`2 ^ 14 * q * log #V * log r * #V / δ` elements, and the container `C = g S` carries a
hypergraph `G` on `C` with nonempty edges that covers `H[C]` and has `q`-weight at most
`δ * q * #C`.

The requirement that the edges of `G` be nonempty is what makes the last item non-trivial: the
hypergraph whose only edge is `∅` covers everything with `q`-weight `1`. -/
theorem exists_containers_cover (hV : 2 ≤ V(H).ncard) {r : ℕ} (hr : 2 ≤ r) (hH : H.IsBounded r)
    {q δ : ℝ} (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      S.ncard ≤ 2 ^ 14 * q * Real.log V(H).ncard * Real.log r * V(H).ncard / δ ∧
      ∃ G : Hypergraph α, V(G) = F.container S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
        G.Covers (H.induce (F.container S)) ∧ G.weight q ≤ δ * q * (F.container S).ncard := by
  have := (finite_of_ncard_pos (by omega : 0 < V(H).ncard)).to_subtype
  rw [exists_containerFingerprintFamily_iff (P := fun S C ↦
    S.ncard ≤ 2 ^ 14 * q * Real.log V(H).ncard * Real.log r * V(H).ncard / δ ∧
      ∃ G : Hypergraph α, V(G) = C ∧ (∀ e ∈ E(G), e.Nonempty) ∧ G.Covers (H.induce C) ∧
        G.weight q ≤ δ * q * C.ncard)]
  refine exists_fingerprints_containers_cover_of_comap (R := Set.Nonempty)
    (fun _ he ↦ he.image _) ?_
  obtain ⟨𝒮, g, f, hg, hf⟩ := exists_fingerprints_containers_cover
    (H := H.comap ((↑) : V(H) → α))
    (toFinite _) (r := r) (fun e he ↦ by
      rw [← ncard_image_of_injective _ Subtype.val_injective]
      exact hH _ he) hq₀ hqδ hδ
  refine ⟨𝒮, g, f, hg, fun S hS ↦ ?_⟩
  obtain ⟨hSV, hfV, hcard, hG⟩ := hf S hS
  rw [ncard_vertexSet_comap_val] at hcard
  exact ⟨hSV, hfV, hcard.trans (mul_roundCount_le hV hr hq₀.le (hq₀.trans hqδ).le), hG⟩

/-- Under the hypothesis on covers of `Hypergraph.setBernoulli_real_indepSets_le_exp`, a set of
vertices `C` with a light cover of `H[C]` misses at least `2 * δ * #V(H)` vertices. -/
private lemma two_mul_ncard_le_ncard_sdiff (hV : V(H).Finite) {q δ : ℝ} (hq₀ : 0 < q)
    (hδ₀ : 0 ≤ δ)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) → G.Covers H →
      4 * δ * q * V(H).ncard ≤ G.weight q)
    {C : Set α} (hC : C ⊆ V(H)) {G : Hypergraph α} (hGV : V(G) = C)
    (hGne : ∀ e ∈ E(G), e.Nonempty) (hGcov : G.Covers (H.induce C))
    (hGw : G.weight q ≤ δ * q * C.ncard) :
    2 * δ * V(H).ncard ≤ (V(H) \ C).ncard := by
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
  exact le_of_mul_le_mul_left (by linarith [(by positivity : 0 ≤ δ * q * V(H).ncard)] :
    q * (2 * δ * V(H).ncard) ≤ q * (V(H) \ C).ncard) hq₀

variable [Countable α]

/-- The total mass of the `x / (1 + x)`-random subset of `u`: for `x ≥ 0`, the sum of `x ^ #S` over
a family of subsets `S` of a finite set `u` is at most `(1 + x) ^ #u`. -/
private lemma finsum_mem_pow_ncard_le {u : Set α} (hu : u.Finite) {𝒮 : Set (Set α)}
    (h𝒮 : ∀ S ∈ 𝒮, S ⊆ u) {x : ℝ} (hx : 0 ≤ x) :
    ∑ᶠ S ∈ 𝒮, x ^ S.ncard ≤ (1 + x) ^ u.ncard := by
  have h1x : 0 < 1 + x := by linarith
  set y : unitInterval := ⟨x / (1 + x), div_nonneg hx h1x.le, (div_le_one h1x).2 (by linarith)⟩
  have key : ∀ S ∈ 𝒮,
      x ^ S.ncard = (1 + x) ^ u.ncard * ((y : ℝ) ^ S.ncard * (1 - y) ^ (u \ S).ncard) := by
    intro S hS
    rw [← ncard_sdiff_add_ncard_of_subset (h𝒮 S hS) hu, pow_add]
    simp only [y]
    rw [one_sub_div h1x.ne', add_sub_cancel_right, div_pow, div_pow]
    field_simp
    rw [one_pow, mul_one]
  rw [finsum_mem_congr rfl key, ← mul_finsum_mem,
    ← setBernoulli_real_eq_finsum_pow_of_subset hu h𝒮 y]
  exact mul_le_of_le_one_right (by positivity) measureReal_le_one

/-- For `x ≥ 0`, the sum of `x ^ #S` over a finite family of subsets `S` of a finite set `u` is at
most `exp (x * #u)`. -/
private lemma sum_pow_ncard_le_exp {u : Set α} (hu : u.Finite) {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Finite)
    (hS : ∀ S ∈ 𝒮, S ⊆ u) {x : ℝ} (hx : 0 ≤ x) :
    ∑ S ∈ h𝒮.toFinset, x ^ S.ncard ≤ Real.exp (x * u.ncard) := by
  rw [← finsum_mem_eq_finite_toFinset_sum _ h𝒮, mul_comm, Real.exp_nat_mul]
  grw [finsum_mem_pow_ncard_le hu hS hx, add_comm, Real.add_one_le_exp]

/-- **The union bound over the fingerprints.** Let `𝒮` be a finite family and `f`, `g` maps such
that `f I ∈ 𝒮` and `f I ⊆ I ⊆ g (f I)` for every independent set `I`, and such that every
container `g S` consists of vertices of `H`. Then the `p`-random subset of `V(H)` is independent
with probability at most the sum of `p ^ #S * exp (-(p * #(V(H) \ g S)))` over `S ∈ 𝒮`. -/
private lemma setBernoulli_real_indepSets_le_sum (hV : V(H).Finite) (p : unitInterval)
    {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Finite) {f g : Set α → Set α}
    (hf : ∀ I, H.IsIndep I → f I ∈ 𝒮 ∧ f I ⊆ I ∧ I ⊆ g (f I)) (hg : ∀ S ∈ 𝒮, g S ⊆ V(H)) :
    setBer(V(H), p).real H.indepSets ≤
      ∑ S ∈ h𝒮.toFinset, (p : ℝ) ^ S.ncard * Real.exp (-(p * (V(H) \ g S).ncard)) := by
  have hterm : ∀ S ∈ h𝒮.toFinset, setBer(V(H), p).real {J ∈ {J | J ⊆ g S} | S ⊆ J} ≤
      (p : ℝ) ^ S.ncard * Real.exp (-(p * (V(H) \ g S).ncard)) := by
    intro S hS
    have hgV := hg S (h𝒮.mem_toFinset.1 hS)
    by_cases hSg : S ⊆ g S
    · have hsdiff : (V(H) \ S) \ ((V(H) \ S) ∩ g S) = V(H) \ g S := by
        ext v
        have := @hSg v
        simp
        tauto
      rw [setBernoulli_real_sep_subset_eq_pow_mul hV (hSg.trans hgV) p,
        setBernoulli_real_congr (𝓑 := {K | K ⊆ (V(H) \ S) ∩ g S})
          fun K hK ↦ by simp [union_subset_iff, subset_inter_iff, hK, hSg],
        setBernoulli_real_setOf_subset hV.sdiff inter_subset_left p, hsdiff]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (unitInterval.nonneg p) _)
      grw [Real.one_sub_le_exp_neg]
      · rw [← Real.exp_nat_mul, Real.exp_le_exp]
        linarith
      · exact sub_nonneg.2 (unitInterval.le_one p)
    · rw [eq_empty_of_forall_notMem (s := {J ∈ {J | J ⊆ g S} | S ⊆ J})
        fun J ⟨hJ, hSJ⟩ ↦ hSg (hSJ.trans hJ), measureReal_empty]
      exact mul_nonneg (pow_nonneg (unitInterval.nonneg p) _) (Real.exp_pos _).le
  calc setBer(V(H), p).real H.indepSets
      ≤ setBer(V(H), p).real (⋃ S ∈ h𝒮.toFinset, {J ∈ {J | J ⊆ g S} | S ⊆ J}) :=
        measureReal_mono (fun I hI ↦ mem_iUnion₂.2 ⟨f I, h𝒮.mem_toFinset.2 (hf I hI).1,
          (hf I hI).2.2, (hf I hI).2.1⟩) (measure_ne_top _ _)
    _ ≤ ∑ S ∈ h𝒮.toFinset, setBer(V(H), p).real {J ∈ {J | J ⊆ g S} | S ⊆ J} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum hterm

/-- **The contribution of one fingerprint.** If a container misses `σ ≥ 2 * δ * n` vertices and its
fingerprint has `s ≤ a + b * σ` elements, with `a ≤ δ * n * b / 20`, then
`p ^ s * exp (-(p * σ)) ≤ (p * exp (-(p / (3 * b)))) ^ s * exp (-(79 / 60 * (δ * p * n)))`. -/
private lemma pow_mul_exp_neg_le {p δ n σ a b : ℝ} {s : ℕ} (hp : 0 ≤ p) (hb : 0 < b)
    (hσ : 2 * δ * n ≤ σ) (hs : s ≤ a + b * σ) (ha : a ≤ δ * n * b / 20) :
    p ^ s * Real.exp (-(p * σ)) ≤
      (p * Real.exp (-(p / (3 * b)))) ^ s * Real.exp (-(79 / 60 * (δ * p * n))) := by
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  gcongr
  have hsb : s / (3 * b) ≤ σ / 3 + δ * n / 60 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [mul_neg, ← mul_div_assoc, mul_comm _ p, mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_left hsb hp, mul_le_mul_of_nonneg_left hσ hp]

/-- For `0 < δ < 1 / 2`, `log (4 / δ) ≤ 3 * log (1 / δ)`. -/
private lemma log_four_div_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < 1 / 2) :
    Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [Real.div_rpow zero_le_one hδ₀.le, Real.one_rpow, div_le_div_iff₀ hδ₀ (by positivity),
    one_mul, (by norm_num : (3 : ℝ) = (2 : ℕ) + 1), Real.rpow_add_one hδ₀.ne', Real.rpow_natCast]
  nlinarith

/-- **A hypergraph with no light cover is rarely independent.**

Let `H` be a hypergraph on a countable type with a finite vertex set `V` of at least two vertices
whose edges have at most `r` vertices, with `r ≥ 2`, let `0 < q < δ < 1 / 2` and `p ∈ [0, 1]`, and
suppose that

* `2 ^ 17 * log (1 / δ) * log #V * log r * q / δ ≤ p`, and
* every hypergraph on `V` with nonempty edges covering `H` has `q`-weight at least
  `4 * δ * q * #V`.

Then the `p`-random subset of `V` is independent with probability at most `exp (-(δ * p * #V))`.

The containers are those of
`HypergraphContainers.Sprinkle.exists_fingerprints_containers_cover_of_mul_le` with
`m = roundCount #V r`, whose hypothesis `640 * m * q ≤ δ` follows from the first condition and
`p ≤ 1`. Every container `C` misses `σ ≥ 2 * δ * #V` vertices, and its fingerprint `S` has at most
`32 * q * #C + b * σ` elements, with `b = 640 * m * q / δ`. The random set lies between `S` and `C`
with probability at most `p ^ #S * exp (-(p * σ))`, which is at most
`x ^ #S * exp (-(79 / 60 * δ * p * #V))` with `x = p * exp (-(p / (3 * b)))`. The first condition
gives `x ≤ δ * p / 4`, and the sum of `x ^ #S` over the fingerprints is at most `exp (x * #V)`. -/
theorem setBernoulli_real_indepSets_le_exp (hn : 2 ≤ V(H).ncard) {r : ℕ} (hr : 2 ≤ r)
    (hH : H.IsBounded r) {p : unitInterval} {q δ : ℝ} (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2)
    (hp : 2 ^ 17 * Real.log (1 / δ) * Real.log V(H).ncard * Real.log r * q / δ ≤ p)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) → G.Covers H →
      4 * δ * q * V(H).ncard ≤ G.weight q) :
    setBer(V(H), p).real H.indepSets ≤ Real.exp (-(δ * p * V(H).ncard)) := by
  have hV : V(H).Finite := finite_of_ncard_pos (by omega)
  have hδ₀ : 0 < δ := hq₀.trans hqδ
  set n := V(H).ncard
  set m := roundCount n r with hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast one_le_roundCount n r
  have hb₀ : 0 < 640 * m * q / δ := div_pos (mul_pos (by linarith) hq₀) hδ₀
  have hb : 3 * (640 * m * q / δ) * Real.log (4 / δ) ≤ p := by
    have h₀ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith)
    grw [← hp, log_four_div_le hδ₀ hδ, hm, roundCount_le_mul_log hn hr, ← sub_nonneg]
    convert div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15872) (mul_nonneg (mul_nonneg
      (mul_nonneg h₀ (Real.log_natCast_nonneg n)) (Real.log_natCast_nonneg r)) hq₀.le)) hδ₀.le
      using 1
    ring
  have hcase : 640 * m * q ≤ δ := by
    by_contra! h
    have h4 : 1 / 2 ≤ Real.log (4 / δ) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ₀]
      nlinarith [Real.exp_one_lt_d9, Real.exp_le_exp.2 (by norm_num : (1 : ℝ) / 2 ≤ 1),
        Real.exp_pos (1 / 2)]
    nlinarith [unitInterval.le_one p, mul_le_mul ((one_lt_div hδ₀).2 h).le h4 (by norm_num)
      hb₀.le]
  obtain ⟨𝒮, f, g, hf, hg⟩ := exists_fingerprints_containers_cover_of_mul_le hV hH hq₀ hcase hδ
  have h𝒮 : 𝒮.Finite := hV.finite_subsets.subset fun S hS ↦ (hg S hS).1
  have hx : p * Real.exp (-(p / (3 * (640 * m * q / δ)))) ≤ p * (δ / 4) := by
    gcongr
    · exact unitInterval.nonneg p
    rw [← Real.exp_log (by positivity : 0 < δ / 4), Real.exp_le_exp, neg_le, ← Real.log_inv,
      inv_div, le_div_iff₀ (by positivity)]
    linarith
  calc setBer(V(H), p).real H.indepSets
      ≤ ∑ S ∈ h𝒮.toFinset, (p : ℝ) ^ S.ncard * Real.exp (-(p * (V(H) \ g S).ncard)) :=
        setBernoulli_real_indepSets_le_sum hV p h𝒮 hf fun S hS ↦ (hg S hS).2.1
    _ ≤ ∑ S ∈ h𝒮.toFinset, (p * Real.exp (-(p / (3 * (640 * m * q / δ))))) ^ S.ncard *
          Real.exp (-(79 / 60 * (δ * p * n))) := by
        apply Finset.sum_le_sum
        intro S hS
        obtain ⟨-, hgV, hcard, G, hGV, hGne, hGcov, hGw⟩ := hg S (h𝒮.mem_toFinset.1 hS)
        refine pow_mul_exp_neg_le (unitInterval.nonneg p) hb₀
          (two_mul_ncard_le_ncard_sdiff hV hq₀ hδ₀.le hcov hgV hGV hGne hGcov hGw)
          (by rwa [← mul_div_right_comm]) ?_
        have hδn : δ * n * (640 * m * q / δ) / 20 = 32 * m * q * n := by
          field_simp
          ring
        rw [hδn]
        nlinarith [(by exact_mod_cast ncard_le_ncard hgV hV : ((g S).ncard : ℝ) ≤ n),
          mul_nonneg hq₀.le (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ Real.exp (p * (δ / 4) * n) * Real.exp (-(79 / 60 * (δ * p * n))) := by
        rw [← Finset.sum_mul]
        grw [sum_pow_ncard_le_exp hV h𝒮 (fun S hS ↦ (hg S hS).1)
          (mul_nonneg (unitInterval.nonneg p) (Real.exp_pos _).le), hx]
    _ ≤ Real.exp (-(δ * p * n)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_nonneg (mul_nonneg hδ₀.le (unitInterval.nonneg p)) (Nat.cast_nonneg n)]

/-- `Hypergraph.exists_containers_cover`, stated with the fingerprint map `f : ℐ(ℋ) → 𝒮` and the
container map `g : 𝒮 → 2 ^ V(ℋ)` in place of a family of containers. -/
theorem exists_fingerprints_containers_cover {α : Type*} {ℋ : Hypergraph α}
    (hV : 2 ≤ V(ℋ).ncard) {r : ℕ} (hr : 2 ≤ r) (hH : ℋ.IsBounded r) {q δ : ℝ} (hq₀ : 0 < q)
    (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ 𝒮 ⊆ 𝒫 V(ℋ), ∃ (f : ℋ.indepSets → 𝒮) (g : 𝒮 → 𝒫 V(ℋ)),
      (∀ I, (f I : Set α) ⊆ I ∧ (I : Set α) ⊆ g (f I)) ∧
      ∀ S : 𝒮, (S : Set α).ncard ≤ 2 ^ 14 * q * Real.log V(ℋ).ncard * Real.log r * V(ℋ).ncard / δ ∧
        ∃ 𝒢 : Hypergraph α, V(𝒢) = g S ∧ (∀ e ∈ E(𝒢), e.Nonempty) ∧
          𝒢.Covers (ℋ.induce (g S)) ∧ 𝒢.weight q ≤ δ * q * (g S : Set α).ncard := by
  obtain ⟨F, hF⟩ := exists_containers_cover hV hr hH hq₀ hqδ hδ
  exact ⟨F.fingerprints, F.fingerprint_subset_vertexSet,
    fun I ↦ ⟨F.fingerprint I, F.fingerprint_mem I I.2⟩,
    fun S ↦ ⟨F.container S, F.container_subset_vertexSet S S.2⟩, fun I ↦ F.sandwich I.2,
    fun S ↦ hF S S.2⟩

/-- `Hypergraph.setBernoulli_real_indepSets_le_exp`, stated with the probability written as a
finite sum and for hypergraphs on an arbitrary type. -/
theorem finsum_prob_indep_le_exp {α : Type*} {ℋ : Hypergraph α} (hV : 2 ≤ V(ℋ).ncard) {r : ℕ}
    (hr : 2 ≤ r) (hH : ℋ.IsBounded r) {p q δ : ℝ} (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hqδ : q < δ)
    (hδ : δ < 1 / 2)
    (hp : 2 ^ 17 * Real.log (1 / δ) * Real.log V(ℋ).ncard * Real.log r * q / δ ≤ p)
    (hcov : ∀ 𝒢 : Hypergraph α, V(𝒢) ⊆ V(ℋ) → (∀ e ∈ E(𝒢), e.Nonempty) →
      𝒢.Covers ℋ → 4 * δ * q * V(ℋ).ncard ≤ 𝒢.weight q) :
    ∑ᶠ J ∈ ℋ.indepSets, p ^ J.ncard * (1 - p) ^ (V(ℋ) \ J).ncard ≤
      Real.exp (-(δ * p * V(ℋ).ncard)) := by
  have := (finite_of_ncard_pos (by omega : 0 < V(ℋ).ncard)).to_subtype
  have hδ₀ : 0 < δ := hq₀.trans hqδ
  have hp₀ : 0 ≤ p := by
    grw [← hp]
    have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith)
    have := Real.log_natCast_nonneg V(ℋ).ncard
    have := Real.log_natCast_nonneg r
    positivity
  set ℋ' := ℋ.comap ((↑) : V(ℋ) → α)
  have hH' : ℋ'.image (↑) = ℋ := image_comap_val ℋ
  have hsum := finsum_mem_isIndep_image (G := ℋ') Subtype.val_injective ∅
    fun a b ↦ p ^ a * (1 - p) ^ b
  have h₀ : {J | ℋ'.IsIndep J ∧ ∅ ⊆ J} = ℋ'.indepSets := by
    ext
    simp
  rw [image_empty, hH', h₀, ← setBernoulli_real_eq_finsum_pow_of_subset (toFinite _)
    (𝓐 := ℋ'.indepSets) (fun J hJ ↦ IsIndep.subset_vertexSet hJ) ⟨p, hp₀, hp₁⟩] at hsum
  have h₁ : ℋ.indepSets = {J | ℋ.IsIndep J ∧ ∅ ⊆ J} := by
    ext
    simp
  rw [h₁, hsum, ← ncard_vertexSet_comap_val]
  refine setBernoulli_real_indepSets_le_exp (by rwa [ncard_vertexSet_comap_val]) hr
    (fun e he ↦ ?_) hq₀ hqδ hδ (by rwa [ncard_vertexSet_comap_val]) fun 𝒢 hGV hGne hGcov ↦ ?_
  · rw [← ncard_image_of_injective _ Subtype.val_injective]
    exact hH _ he
  · have hcov' := hGcov.image ((↑) : V(ℋ) → α)
    rw [hH'] at hcov'
    have h := hcov (𝒢.image (↑)) (by simp) (by rintro _ ⟨e, he, rfl⟩; exact (hGne e he).image _)
      hcov'
    rw [ncard_vertexSet_comap_val, ← weight_image Subtype.val_injective 𝒢 q]
    exact h

end Hypergraph
