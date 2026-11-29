/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Container.Basic
public import HypergraphContainers.Hypergraph.Degree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import HypergraphContainers.Cover

/-!
# The traditional (packaged) hypergraph container theorem

This file derives the traditional container theorem from the cover container lemma
`Hypergraph.exists_containers_cover`, in the form given to the latter by the sprinkling argument of
`HypergraphContainers.Sprinkle`.

Both statements describe the independent sets of an `r`-uniform hypergraph `H` by fingerprints and
containers; they differ in the notion of almost independence used for the containers. The cover
lemma asserts that `H[C]` is covered by a hypergraph of small `q`-weight all of whose edges are
nonempty, whereas the packaged theorem asserts that no subhypergraph of `H[C]` satisfies a balanced
supersaturation condition. The latter is the form in which container theorems are usually applied,
since it removes the need to recurse.

## The role of `τ`

Campos and Samotij derive their packaged theorem (Theorem D) from their cover container lemma
(Theorem A), whose covers consist of edges with at least two vertices; the balanced supersaturation
condition, which constrains `Δ_ℓ(Hₛ)` only for `ℓ ∈ {2, …, r}`, then suffices. The covers produced
by the sprinkling argument may also contain singletons, and no constraint on `Δ_ℓ` for `ℓ ≥ 2`
bounds the degree of a single vertex.

The deduction is therefore run against a subhypergraph `Hₛ` whose maximum degree is additionally
required to satisfy `Δ_1(Hₛ) < τ e(Hₛ)/|C|`, for a parameter `τ` fed back into the fingerprint
bound. Since `∑_{v ∈ C} deg_{Hₛ} v = r e(Hₛ)`, this condition always fails for `τ ≤ r`, so the
theorem below is vacuous unless `r < τ`; taking `τ = 2r` asks that `Hₛ` be nearly regular, its
maximum degree being less than twice its average degree, and gives fingerprints of size
`O(r q (log|V|)(log r) |V|)`.

## Main results

* `Hypergraph.exists_containers_packaged` is the packaged container theorem.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

@[expose] public section

open scoped Hypergraph

namespace Hypergraph

open scoped Classical in
private lemma card_le_sum_filter_of_cover {α β : Type*}
    (𝓢 : Finset α) (𝓖 : Finset β) (R : β → α → Prop)
    (hcov : ∀ F ∈ 𝓢, ∃ E ∈ 𝓖, R E F) :
    𝓢.card ≤ ∑ E ∈ 𝓖, {F ∈ 𝓢 | R E F}.card := by
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro F hF
  obtain ⟨E, hE, hEF⟩ := hcov F hF
  exact Finset.mem_biUnion.2 ⟨E, hE, Finset.mem_filter.2 ⟨hF, hEF⟩⟩

private lemma no_balanced_subhypergraph_of_cover {α : Type*} {H G : Hypergraph α}
    {C : Set α} (hCfin : C.Finite) {r : ℕ} (hH : H.IsUniform r)
    {q δ τ : ℝ} (hq₀ : 0 < q) (hτ : 1 ≤ τ) (hδτ : δ * τ ≤ 1) (hGV : V(G) = C)
    (hGne : ∀ e ∈ E(G), e.Nonempty) (hGcov : G.Covers (H.induce C))
    (hGwt : G.weight q ≤ δ * q * C.ncard) :
    ¬ ∃ Hₛ : Hypergraph α, V(Hₛ) = C ∧ E(Hₛ) ⊆ E(H.induce C) ∧
      (Hₛ.maxDegree 1 : ℝ) < τ * E(Hₛ).ncard / C.ncard ∧
      ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r →
        (Hₛ.maxDegree ℓ : ℝ) < q ^ (ℓ - 1) * E(Hₛ).ncard / C.ncard := by
  classical
  rintro ⟨Hₛ, hHₛV, hHₛE, hbal₁, hbal⟩
  have hVsfin : V(Hₛ).Finite := by simpa [hHₛV] using hCfin
  have hVGfin : V(G).Finite := by simpa [hGV] using hCfin
  set 𝓢 : Finset (Set α) := (finite_edgeSet hVsfin).toFinset with h𝓢def
  set 𝓖 : Finset (Set α) := (finite_edgeSet hVGfin).toFinset with h𝓖def
  have h𝓢coe : (𝓢 : Set (Set α)) = E(Hₛ) := (finite_edgeSet hVsfin).coe_toFinset
  have h𝓖coe : (𝓖 : Set (Set α)) = E(G) := (finite_edgeSet hVGfin).coe_toFinset
  have hmem𝓢 : ∀ F, F ∈ 𝓢 ↔ F ∈ E(Hₛ) := fun F ↦ by rw [← Finset.mem_coe, h𝓢coe]
  have hmem𝓖 : ∀ E, E ∈ 𝓖 ↔ E ∈ E(G) := fun E ↦ by rw [← Finset.mem_coe, h𝓖coe]
  have hcard𝓢 : E(Hₛ).ncard = 𝓢.card := by rw [← h𝓢coe, Set.ncard_coe_finset]
  have hdeg : ∀ E : Set α, Hₛ.degree E = {F ∈ 𝓢 | E ⊆ F}.card := by
    intro E
    have hsep : {F ∈ E(Hₛ) | E ⊆ F} =
        (({F ∈ 𝓢 | E ⊆ F} : Finset (Set α)) : Set (Set α)) := by
      ext F
      simp [hmem𝓢 F]
    rw [Hypergraph.degree, hsep, Set.ncard_coe_finset]
  -- the `ℓ = 1` condition already forces the container and the subhypergraph to be nonempty
  have hpos : (0 : ℝ) < τ * E(Hₛ).ncard / C.ncard :=
    lt_of_le_of_lt (Nat.cast_nonneg _) hbal₁
  have hcpos : (0 : ℝ) < C.ncard := by
    rcases (Nat.cast_nonneg C.ncard : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hepos : (0 : ℝ) < E(Hₛ).ncard := by
    rcases (Nat.cast_nonneg E(Hₛ).ncard : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · rw [lt_div_iff₀ hcpos, zero_mul, ← h, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have h𝓢ne : 𝓢.Nonempty := by
    rw [← Finset.card_pos, ← hcard𝓢]
    exact_mod_cast hepos
  have h𝓖ne : 𝓖.Nonempty := by
    obtain ⟨F, hF⟩ := h𝓢ne
    obtain ⟨E, hE, -⟩ := hGcov F (hHₛE ((hmem𝓢 F).1 hF))
    exact ⟨E, (hmem𝓖 E).2 hE⟩
  have hcardE : ∀ E ∈ 𝓖, 1 ≤ E.ncard := by
    intro E hE
    have hEG : E ∈ E(G) := (hmem𝓖 E).1 hE
    have hEC : E ⊆ C := hGV ▸ Hypergraph.subset_vertexSet_of_mem_edgeSet hEG
    exact (Set.ncard_pos (hCfin.subset hEC)).2 (hGne E hEG)
  -- the coefficient that each edge of the cover contributes
  set w : Set α → ℝ := fun E ↦ if E.ncard = 1 then τ else q ^ (E.ncard - 1) with hwdef
  have hwpos : ∀ E : Set α, 0 < w E := by
    intro E
    simp only [hwdef]
    by_cases h : E.ncard = 1
    · rw [ite_eq_left h]
      linarith
    · rw [ite_eq_right h]
      exact pow_pos hq₀ _
  have hstep1 : 𝓢.card ≤ ∑ E ∈ 𝓖, {F ∈ 𝓢 | E ⊆ F}.card := by
    apply card_le_sum_filter_of_cover 𝓢 𝓖 (· ⊆ ·)
    intro F hF
    obtain ⟨E, hE, hEF⟩ := hGcov F (hHₛE ((hmem𝓢 F).1 hF))
    exact ⟨E, (hmem𝓖 E).2 hE, hEF⟩
  have hstep2 : ∀ E ∈ 𝓖, ({F ∈ 𝓢 | E ⊆ F}.card : ℝ)
      < w E * E(Hₛ).ncard / C.ncard := by
    intro E hE
    have hEG : E ∈ E(G) := (hmem𝓖 E).1 hE
    have hEC : E ⊆ C := hGV ▸ Hypergraph.subset_vertexSet_of_mem_edgeSet hEG
    have hEHₛ : E ⊆ V(Hₛ) := by rw [hHₛV]; exact hEC
    by_cases hle : E.ncard ≤ r
    · rw [← hdeg E]
      rcases (hcardE E hE).lt_or_eq with h2 | h1
      · have hw : w E = q ^ (E.ncard - 1) := by
          simp only [hwdef]
          rw [ite_eq_right h2.ne']
        rw [hw]
        exact lt_of_le_of_lt
          (Nat.cast_le.2 (Hypergraph.degree_le_maxDegree hVsfin hEHₛ rfl))
          (hbal E.ncard h2 hle)
      · have hw : w E = τ := by
          simp only [hwdef]
          rw [ite_eq_left h1.symm]
        rw [hw]
        exact lt_of_le_of_lt
          (Nat.cast_le.2 (Hypergraph.degree_le_maxDegree hVsfin hEHₛ h1.symm)) hbal₁
    · have hzero : {F ∈ 𝓢 | E ⊆ F} = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro F hF hEF
        have hFH := hHₛE ((hmem𝓢 F).1 hF)
        apply hle
        rw [← hH F hFH.1]
        exact Set.ncard_le_ncard hEF (hCfin.subset hFH.2)
      rw [hzero, Finset.card_empty, Nat.cast_zero]
      exact div_pos (mul_pos (hwpos E) hepos) hcpos
  -- the total coefficient is at most `|C|`
  have hsumu : q * ∑ E ∈ 𝓖, q ^ (E.ncard - 1) = G.weight q := by
    rw [weight, ← h𝓖coe, finsum_mem_coe_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    rw [← pow_succ', Nat.sub_add_cancel (hcardE E hE)]
  have hule : ∑ E ∈ 𝓖, q ^ (E.ncard - 1) ≤ δ * C.ncard := by
    refine le_of_mul_le_mul_left ?_ hq₀
    rw [hsumu]
    calc G.weight q ≤ δ * q * C.ncard := hGwt
      _ = q * (δ * C.ncard) := by ring
  have hu0 : (0 : ℝ) ≤ ∑ E ∈ 𝓖, q ^ (E.ncard - 1) :=
    Finset.sum_nonneg fun E _ ↦ (pow_pos hq₀ _).le
  have hs : ((({E ∈ 𝓖 | E.ncard = 1} : Finset (Set α)).card : ℝ)) ≤ δ * C.ncard := by
    have hone : ∀ E ∈ ({E ∈ 𝓖 | E.ncard = 1} : Finset (Set α)),
        q ^ (E.ncard - 1) = (1 : ℝ) := by
      intro E hE
      rw [(Finset.mem_filter.1 hE).2]
      norm_num
    have h1 : ((({E ∈ 𝓖 | E.ncard = 1} : Finset (Set α)).card : ℝ))
        = ∑ E ∈ {E ∈ 𝓖 | E.ncard = 1}, q ^ (E.ncard - 1) := by
      rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun E _ _ ↦ (pow_pos hq₀ _).le)) hule
  have hwsum : ∑ E ∈ 𝓖, w E ≤ C.ncard := by
    have hpt : ∀ E ∈ 𝓖, w E = q ^ (E.ncard - 1) + (if E.ncard = 1 then τ - 1 else 0) := by
      intro E _
      simp only [hwdef]
      by_cases h : E.ncard = 1
      · rw [ite_eq_left h, h]
        norm_num
      · rw [ite_eq_right h, ite_eq_right h]
        ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    have hδC0 : (0 : ℝ) ≤ δ * C.ncard := hu0.trans hule
    have h1 : ((({E ∈ 𝓖 | E.ncard = 1} : Finset (Set α)).card : ℝ)) * (τ - 1)
        ≤ (δ * C.ncard) * (τ - 1) := mul_le_mul_of_nonneg_right hs (by linarith)
    have h2 : (δ * C.ncard) * τ ≤ C.ncard := by
      nlinarith [mul_le_mul_of_nonneg_right hδτ hcpos.le]
    linarith
  have hstep3 : ∑ E ∈ 𝓖, w E * E(Hₛ).ncard / C.ncard ≤ E(Hₛ).ncard := by
    rw [← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ hcpos]
    nlinarith [hwsum, hepos]
  apply (lt_irrefl (E(Hₛ).ncard : ℝ))
  apply (lt_of_le_of_lt ?_ (Finset.sum_lt_sum_of_nonempty h𝓖ne hstep2)).trans_le hstep3
  rw [hcard𝓢]
  exact_mod_cast hstep1

/-- **The traditional (packaged) hypergraph container theorem.**

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`, with `r ≥ 2` and `|V| ≥ 2`, and
let `0 < q` and `2 < τ` with `qτ < 1`. There are a family `𝒮 ⊆ 2^V` of fingerprints and maps
`g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `13000 τ q (log |V|)(log r) |V|` elements;
* for every `S ∈ 𝒮`, writing `C = f S`, there is no subhypergraph `Hₛ ⊆ H[C]` with
  `Δ_1(Hₛ) < τ e(Hₛ)/|C|` and `Δ_ℓ(Hₛ) < q^(ℓ-1) e(Hₛ)/|C|` for all `ℓ ∈ {2, …, r}`.

The last item is the negation of the balanced supersaturation condition that would let one build a
small family of containers for the independent sets of `H[C]` by applying a basic container lemma
again: the containers are already as good as recursion could make them. This is what makes the
statement `packaged`, i.e. directly applicable without an explicit recursive procedure, in the
manner of [BalMorSam15, Theorem 2.2], [BalSam20, Theorem 1.6] and [SaxTho15, Corollary 3.6].

It is deduced from `Hypergraph.exists_containers_cover` with `δ = 1/τ`: a hypergraph `G` of
`q`-weight at most `q|C|/τ` covering `H[C]` precludes the existence of such an `Hₛ`, since covering
gives `e(Hₛ) ≤ ∑_{E ∈ G} deg_{Hₛ} E < e(Hₛ)`, the singletons of `G` — of which there are at most
`|C|/τ` — being charged `τ e(Hₛ)/|C|` each and the remaining edges `q^(|E|-1) e(Hₛ)/|C|`.

The condition on `Δ_1` cannot be dropped, and is vacuous for `τ ≤ r`: the degrees of `Hₛ` sum to
`r e(Hₛ)`, so `Δ_1(Hₛ) ≥ r e(Hₛ)/|C|` always. Taking `τ = 2r` requires `Hₛ` to have maximum degree
less than twice its average degree and gives fingerprints of size `O(r q (log|V|)(log r)|V|)`,
against the `8r²p|V|` of the paper's Theorem D. -/
theorem exists_containers_packaged {α : Type*} {H : Hypergraph α}
    (hV : 2 ≤ V(H).ncard) {r : ℕ} (hr : 2 ≤ r) (hH : H.IsUniform r) {q τ : ℝ}
    (hq₀ : 0 < q) (hτ : 2 < τ) (hqτ : q * τ < 1) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      (S.ncard : ℝ) ≤ 13000 * τ * q * Real.log V(H).ncard * Real.log r * V(H).ncard ∧
      ¬ ∃ Hₛ : Hypergraph α, V(Hₛ) = F.container S ∧
        E(Hₛ) ⊆ E(H.induce (F.container S)) ∧
        (Hₛ.maxDegree 1 : ℝ) < τ * E(Hₛ).ncard / (F.container S).ncard ∧
        ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r →
          (Hₛ.maxDegree ℓ : ℝ) < q ^ (ℓ - 1) * E(Hₛ).ncard / (F.container S).ncard := by
  have hτ₀ : (0 : ℝ) < τ := by linarith
  obtain ⟨F, hrest⟩ := exists_containers_cover hV hr hH.isBounded hq₀
    (δ := 1 / τ) (by rw [lt_div_iff₀ hτ₀]; exact hqτ)
    (by rw [div_lt_div_iff_of_pos_left one_pos hτ₀ two_pos]; exact hτ)
  refine ⟨F, fun S hS ↦ ?_⟩
  obtain ⟨hcard, G, hGV, hGne, hGcov, hGwt⟩ := hrest S hS
  refine ⟨?_, no_balanced_subhypergraph_of_cover
    ((Set.finite_of_ncard_pos (by omega)).subset (F.container_subset_vertexSet S hS)) hH hq₀
    (by linarith)
    (by rw [div_mul_cancel₀ _ hτ₀.ne']) hGV hGne hGcov hGwt⟩
  calc (S.ncard : ℝ)
      ≤ 13000 * q * Real.log V(H).ncard * Real.log r * V(H).ncard / (1 / τ) := hcard
    _ = 13000 * τ * q * Real.log V(H).ncard * Real.log r * V(H).ncard := by
        field_simp

end Hypergraph
