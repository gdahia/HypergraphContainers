/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Algorithm
import HypergraphContainers.Defs

/-!
# Hypergraph container lemmas

This file states the *cover* hypergraph container lemma of Marcelo Campos and Wojciech Samotij,
*Towards an optimal hypergraph container lemma*
([arXiv:2408.06617](https://arxiv.org/abs/2408.06617)), together with the traditional, `packaged`
container theorem that they derive from it.

Both statements say that the independent sets of an `r`-uniform hypergraph `H` on a finite vertex
set `V` can be described by a family `𝒮` of *fingerprints* together with maps `g : ℐ(H) → 𝒮` and
`f : 𝒮 → 2^V` such that `g I ⊆ I ⊆ f (g I)` for every independent set `I`, each fingerprint is
small, and each *container* `C = f S` is *almost independent*. They differ in the notion of almost
independence that they use.

* `Combinatorics.Hypergraph.exists_containers_cover` (Theorem A) asserts that `H[C]` is covered by
  a hypergraph of small `p`-weight all of whose edges have at least two vertices.
* `Combinatorics.Hypergraph.exists_containers_packaged` (Theorem D) asserts instead that no
  subhypergraph of `H[C]` satisfies a balanced supersaturation condition; this is the form in
  which container theorems are usually applied, since it removes the need to recurse.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*][CamSam24]
-/

open scoped Hypergraph

/-- **The cover hypergraph container lemma** (Theorem A).

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`. For every `p ∈ (0, 1/(8r²)]`
there are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `8r²p|V|` elements;
* for every `S ∈ 𝒮`, the container `C = f S` carries a hypergraph `G` with `w_p(G) ≤ p|C|` that
  covers `H[C]` and all of whose edges have at least two vertices.

The condition that the edges of `G` have at least two vertices is what makes the last item
non-trivial: every hypergraph on `C` is covered by the hypergraph of singletons, whose `p`-weight
is exactly `p|C|`. -/
theorem Combinatorics.Hypergraph.exists_containers_cover {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : H.IsUniform r) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ G.weight p ≤ p * (f S).ncard := by
  classical
  -- Transfer everything to the finite vertex set `V` and the finite family `𝓗₀`.
  set V : Finset α := hV.toFinset with hVdef
  have hVcoe : (V : Set α) = V(H) := hV.coe_toFinset
  set toF : Set α → Finset α := fun s ↦ {v ∈ V | v ∈ s} with htoFdef
  have htoF : ∀ s ⊆ V(H), ((toF s : Finset α) : Set α) = s := by
    intro s hs
    ext x
    simp only [htoFdef, Finset.coe_filter, Set.mem_setOf_eq, ← Finset.mem_coe, hVcoe]
    exact ⟨And.right, fun hx ↦ ⟨hs hx, hx⟩⟩
  have htoFfin : ∀ K : Finset α, K ⊆ V → toF (K : Set α) = K := by
    intro K hK
    ext x
    simp only [htoFdef, Finset.mem_filter, Finset.mem_coe]
    exact ⟨And.right, fun hx ↦ ⟨hK hx, hx⟩⟩
  set 𝓗₀ : Finset (Finset α) := {E ∈ V.powerset | (E : Set α) ∈ E(H)} with h𝓗₀def
  have hmem𝓗₀ : ∀ E : Finset α, E ∈ 𝓗₀ ↔ (E : Set α) ∈ E(H) := by
    intro E
    rw [h𝓗₀def, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨And.right, fun hE ↦ ⟨fun x hx ↦ ?_, hE⟩⟩
    rw [← Finset.mem_coe, hVcoe]
    exact Hypergraph.subset_vertexSet_of_mem_edgeSet hE hx
  obtain ⟨𝒮f, gf, ff, hmain, hfing⟩ :=
    HypergraphContainers.exists_containers_finset (V := V) (𝓗₀ := 𝓗₀)
      (fun E hE ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1)
      (fun E hE ↦ by rw [← Set.ncard_coe_finset]; exact hH _ ((hmem𝓗₀ E).1 hE)) hp₀ hp
  -- The independent sets of `H` correspond to the sets avoiding every member of `𝓗₀`.
  have hindep : ∀ I ∈ H.indepSets, toF I ⊆ V ∧ ∀ E ∈ 𝓗₀, ¬ E ⊆ toF I := by
    intro I hI
    refine ⟨Finset.filter_subset .., fun E hE hEI ↦ hI.2 _ ((hmem𝓗₀ E).1 hE) ?_⟩
    rw [← htoF I hI.1]
    exact_mod_cast hEI
  refine ⟨(fun S : Finset α ↦ (S : Set α)) '' (𝒮f : Set (Finset α)),
    fun I ↦ ((gf (toF I) : Finset α) : Set α), fun S ↦ ((ff (toF S) : Finset α) : Set α),
    fun I hI ↦ ?_, ?_⟩
  · dsimp only
    obtain ⟨hmem, hsub, hsup⟩ := hmain (toF I) (hindep I hI).1 (hindep I hI).2
    refine ⟨⟨gf (toF I), hmem, rfl⟩, ?_, ?_⟩
    · exact (Finset.coe_subset.2 hsub).trans (htoF I hI.1).subset
    · rw [htoFfin _ (hfing _ hmem).1]
      exact (htoF I hI.1).symm.subset.trans (Finset.coe_subset.2 hsup)
  · rintro S ⟨Sf, hSf, rfl⟩
    dsimp only
    obtain ⟨hSV, hfV, hcard, 𝓖, h𝓖sub, h𝓖two, h𝓖cov, h𝓖wt⟩ := hfing Sf hSf
    rw [htoFfin Sf hSV]
    have hcoeff : ((ff Sf : Finset α) : Set α) ⊆ V(H) := by
      rw [← hVcoe]
      exact_mod_cast hfV
    refine ⟨by rw [← hVcoe]; exact_mod_cast hSV, hcoeff, ?_, ?_⟩
    · rw [Set.ncard_coe_finset, ← hVcoe, Set.ncard_coe_finset]
      exact hcard
    · refine ⟨⟨((ff Sf : Finset α) : Set α), ((𝓖.image (fun E : Finset α ↦ (E : Set α))) :
        Set (Set α)), fun e he ↦ ?_⟩, rfl, fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
      · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 he
        exact_mod_cast h𝓖sub E hE
      · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 he
        rw [Set.ncard_coe_finset]
        exact h𝓖two E hE
      · obtain ⟨E, hE, hEe⟩ := h𝓖cov (toF e) ((hmem𝓗₀ _).2 (by
          rw [htoF e (Hypergraph.subset_vertexSet_of_mem_edgeSet he.1)]
          exact he.1)) (by
            rw [← Finset.coe_subset, htoF e (Hypergraph.subset_vertexSet_of_mem_edgeSet he.1)]
            exact he.2)
        refine ⟨(E : Set α), Finset.mem_coe.2 (Finset.mem_image_of_mem _ hE), ?_⟩
        rw [← htoF e (Hypergraph.subset_vertexSet_of_mem_edgeSet he.1)]
        exact_mod_cast hEe
      · rw [Hypergraph.weight, Set.ncard_coe_finset]
        refine le_trans (le_of_eq ?_) h𝓖wt
        rw [finsum_mem_coe_finset, Finset.sum_image fun x _ y _ hxy ↦ Finset.coe_injective hxy,
          HypergraphContainers.wt]
        exact Finset.sum_congr rfl fun E _ ↦ by rw [Set.ncard_coe_finset]

/-- **The traditional (packaged) hypergraph container theorem** (Theorem D).

Let `H` be an `r`-uniform hypergraph with `r ≥ 2` and a finite vertex set `V`. For every
`p ∈ (0, 1/(8r²)]`
there are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `8r²p|V|` elements;
* for every `S ∈ 𝒮`, writing `C = f S`, there is no subhypergraph `Hₛ ⊆ H[C]` with
  `Δ_ℓ(Hₛ) < p^(ℓ-1) e(Hₛ)/|C|` for all `ℓ ∈ {2, …, r}`.

The last item is the negation of the balanced supersaturation condition that would let one build a
small family of containers for the independent sets of `H[C]` by applying a basic container lemma
again: the containers are already as good as recursion could make them. This is what makes the
statement `packaged`, i.e. directly applicable without an explicit recursive procedure, in the
manner of [BalMorSam15, Theorem 2.2], [BalSam20, Theorem 1.6] and [SaxTho15, Corollary 3.6].

Campos and Samotij derive this from `Combinatorics.Hypergraph.exists_containers_cover`: a
hypergraph `G` of `p`-weight at most `p|C|` covering `H[C]` precludes the existence of such an
`Hₛ`, since covering gives `e(Hₛ) ≤ ∑_{E ∈ G} deg_{Hₛ} E < w_p(G) · e(Hₛ)/(p|C|) ≤ e(Hₛ)`.

The hypothesis `2 ≤ r`, left implicit in the paper, is necessary: when `r ≤ 1` the range
`ℓ ∈ {2, …, r}` is empty, so the balanced supersaturation condition holds vacuously and the
subhypergraph of `H[C]` with no edges witnesses the existential that the last item negates. -/
theorem Combinatorics.Hypergraph.exists_containers_packaged {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hr : 2 ≤ r) (hH : H.IsUniform r) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard ∧
        ¬ ∃ Hₛ : Hypergraph α, V(Hₛ) = f S ∧ E(Hₛ) ⊆ E(H.induce (f S)) ∧
          ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r →
            (Hₛ.maxDegree ℓ : ℝ) < p ^ (ℓ - 1) * E(Hₛ).ncard / (f S).ncard := by
  classical
  obtain ⟨𝒮, g, f, hmain, hrest⟩ := Combinatorics.Hypergraph.exists_containers_cover hV hH hp₀ hp
  refine ⟨𝒮, g, f, hmain, fun S hS ↦ ?_⟩
  obtain ⟨hSV, hfV, hcard, G, hGV, hG2, hGcov, hGwt⟩ := hrest S hS
  refine ⟨hSV, hfV, hcard, ?_⟩
  rintro ⟨Hₛ, hHₛV, hHₛE, hbal⟩
  -- Every set in sight is finite, so we may reason with `Finset`s.
  have hCfin : (f S).Finite := hV.subset hfV
  have hVsfin : V(Hₛ).Finite := by rw [hHₛV]; exact hCfin
  have hEsfin : E(Hₛ).Finite :=
    hVsfin.finite_subsets.subset fun e he ↦ Hypergraph.subset_vertexSet_of_mem_edgeSet he
  have hVGfin : V(G).Finite := by rw [hGV]; exact hCfin
  have hEGfin : E(G).Finite :=
    hVGfin.finite_subsets.subset fun e he ↦ Hypergraph.subset_vertexSet_of_mem_edgeSet he
  set 𝓢 : Finset (Set α) := hEsfin.toFinset with h𝓢def
  set 𝓖 : Finset (Set α) := hEGfin.toFinset with h𝓖def
  have h𝓢coe : (𝓢 : Set (Set α)) = E(Hₛ) := hEsfin.coe_toFinset
  have h𝓖coe : (𝓖 : Set (Set α)) = E(G) := hEGfin.coe_toFinset
  have hmem𝓢 : ∀ F, F ∈ 𝓢 ↔ F ∈ E(Hₛ) := fun F ↦ by rw [← Finset.mem_coe, h𝓢coe]
  have hmem𝓖 : ∀ E, E ∈ 𝓖 ↔ E ∈ E(G) := fun E ↦ by rw [← Finset.mem_coe, h𝓖coe]
  have hcard𝓢 : E(Hₛ).ncard = 𝓢.card := by rw [← h𝓢coe, Set.ncard_coe_finset]
  have hdeg : ∀ E : Set α, Hₛ.degree E = {F ∈ 𝓢 | E ⊆ F}.card := by
    intro E
    have hsep : {F ∈ E(Hₛ) | E ⊆ F} = (({F ∈ 𝓢 | E ⊆ F} : Finset (Set α)) : Set (Set α)) := by
      ext F
      simp [hmem𝓢 F]
    rw [Hypergraph.degree_def, hsep, Set.ncard_coe_finset]
  -- The balancedness condition at `ℓ = 2` forces the container and `Hₛ` to be nonempty.
  have hpos : (0 : ℝ) < p ^ (2 - 1) * E(Hₛ).ncard / (f S).ncard :=
    lt_of_le_of_lt (Nat.cast_nonneg _) (hbal 2 le_rfl hr)
  have hcpos : (0 : ℝ) < (f S).ncard := by
    rcases (Nat.cast_nonneg (f S).ncard : (0 : ℝ) ≤ _).lt_or_eq with h | h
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
  -- Every edge of `Hₛ` contains an edge of `G`, so `e(Hₛ) ≤ ∑_{E ∈ G} deg_{Hₛ} E`.
  have hstep1 : 𝓢.card ≤ ∑ E ∈ 𝓖, {F ∈ 𝓢 | E ⊆ F}.card := by
    refine (Finset.card_le_card (?_ : 𝓢 ⊆ 𝓖.biUnion fun E ↦ {F ∈ 𝓢 | E ⊆ F})).trans
      Finset.card_biUnion_le
    intro F hF
    obtain ⟨E, hE, hEF⟩ := hGcov F (hHₛE ((hmem𝓢 F).1 hF))
    exact Finset.mem_biUnion.2 ⟨E, (hmem𝓖 E).2 hE, Finset.mem_filter.2 ⟨hF, hEF⟩⟩
  -- Each of those degrees is strictly smaller than the balancedness threshold.
  have hstep2 : ∀ E ∈ 𝓖, ({F ∈ 𝓢 | E ⊆ F}.card : ℝ)
      < p ^ (E.ncard - 1) * E(Hₛ).ncard / (f S).ncard := by
    intro E hE
    by_cases hle : E.ncard ≤ r
    · rw [← hdeg E]
      refine lt_of_le_of_lt (Nat.cast_le.2 (Hypergraph.degree_le_maxDegree hVsfin ?_ rfl))
        (hbal E.ncard (hG2 E ((hmem𝓖 E).1 hE)) hle)
      rw [hHₛV, ← hGV]
      exact Hypergraph.subset_vertexSet_of_mem_edgeSet ((hmem𝓖 E).1 hE)
    · have hzero : {F ∈ 𝓢 | E ⊆ F} = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun F hF hEF ↦ hle ?_
        have hFH : F ∈ E(H) := (hHₛE ((hmem𝓢 F).1 hF)).1
        rw [← hH F hFH]
        exact Set.ncard_le_ncard hEF (hV.subset (Hypergraph.subset_vertexSet_of_mem_edgeSet hFH))
      rw [hzero, Finset.card_empty, Nat.cast_zero]
      exact div_pos (mul_pos (pow_pos hp₀ _) hepos) hcpos
  -- The thresholds sum to at most `w_p(G) · e(Hₛ)/(p|C|) ≤ e(Hₛ)`.
  have hstep3 : ∑ E ∈ 𝓖, p ^ (E.ncard - 1) * E(Hₛ).ncard / (f S).ncard ≤ E(Hₛ).ncard := by
    have hsum : p * ∑ E ∈ 𝓖, p ^ (E.ncard - 1) = G.weight p := by
      rw [Hypergraph.weight, ← h𝓖coe, finsum_mem_coe_finset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      rw [← pow_succ', Nat.sub_add_cancel]
      exact le_trans (by norm_num) (hG2 E ((hmem𝓖 E).1 hE))
    have hle : ∑ E ∈ 𝓖, p ^ (E.ncard - 1) ≤ (f S).ncard := by
      refine le_of_mul_le_mul_left ?_ hp₀
      rw [hsum]
      exact hGwt
    rw [← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ hcpos]
    nlinarith
  refine absurd (lt_of_lt_of_le (lt_of_le_of_lt ?_
    (Finset.sum_lt_sum_of_nonempty h𝓖ne hstep2)) hstep3) (lt_irrefl _)
  rw [hcard𝓢]
  exact_mod_cast hstep1
