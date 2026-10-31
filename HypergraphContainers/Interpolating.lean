/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Defs
public import HypergraphContainers.InterpolatingAlgorithm

/-!
# The interpolating hypergraph container lemma

This file proves the container lemma of Marcelo Campos and Wojciech Samotij,
*Towards an optimal hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)),
that interpolates between their cover container lemma (Theorem A) and their hardcore container
lemma (Theorem B): the independent sets of a hypergraph `H` on a finite vertex set `V` can be
described by a family `𝒮` of *fingerprints* together with maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V`
such that `g I ⊆ I ⊆ f (g I)` for every independent set `I`, each fingerprint has at most `p|V|/δ`
elements, and each *container* `C = f S` carries a hypergraph `G` on `C \ S`, all of whose edges
have at least two vertices, that covers `H[C]` and for which
`ℙ(L ⊆ (C \ S)_p | (C \ S)_p ∈ ℐ(G)) ≥ (1 - δ) ^ |L| * p ^ |L|` for every `L ∈ ℐ(G)`.

## Main results

* `Hypergraph.exists_containers_interpolating` is the interpolating container lemma (Theorem E).

It is obtained from `HypergraphContainers.exists_containers_interpolating_finset`, the same
statement for finite families of finite sets, by transferring the finite vertex set of `H` to a
`Finset`.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

@[expose] public section

open scoped Hypergraph

namespace HypergraphContainers

variable {α : Type*} [DecidableEq α] {Vf : Finset α} {𝓖 : Finset (Finset α)}

/-- Independence in a hypergraph presented by finite data is independence of the underlying
family. -/
private lemma isIndep_ofFinset_coe (h𝓖 : ∀ E ∈ 𝓖, E ⊆ Vf) (K : Finset α) :
    (Hypergraph.ofFinset Vf 𝓖 h𝓖).IsIndep (K : Set α) ↔ K ∈ indep Vf 𝓖 := by
  rw [Hypergraph.IsIndep, mem_indep]
  refine and_congr (by rw [Hypergraph.vertexSet_ofFinset]; exact_mod_cast Iff.rfl) ⟨?_, ?_⟩
  · exact fun h E hE hEK ↦ h _ (Hypergraph.mem_edgeSet_ofFinset.2 ⟨E, hE, rfl⟩)
      (by exact_mod_cast hEK)
  · rintro h e he heK
    obtain ⟨E, hE, rfl⟩ := Hypergraph.mem_edgeSet_ofFinset.1 he
    exact h E hE (by exact_mod_cast heK)

omit [DecidableEq α] in
/-- Every independent set of a hypergraph presented by finite data is the coercion of a
`Finset`. -/
private lemma exists_coe_of_isIndep (h𝓖 : ∀ E ∈ 𝓖, E ⊆ Vf) {J : Set α}
    (hJ : (Hypergraph.ofFinset Vf 𝓖 h𝓖).IsIndep J) : ∃ K : Finset α, (K : Set α) = J := by
  classical
  refine ⟨{v ∈ Vf | v ∈ J}, ?_⟩
  ext x
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  exact ⟨And.right, fun hx ↦ ⟨Finset.mem_coe.1 (hJ.1 hx), hx⟩⟩

/-- The probability that the `p`-random subset of the vertex set contains `L` and is independent,
computed from the finite data presenting the hypergraph. -/
private lemma indepProb_ofFinset (h𝓖 : ∀ E ∈ 𝓖, E ⊆ Vf) (p : ℝ) (L : Finset α) :
    (Hypergraph.ofFinset Vf 𝓖 h𝓖).indepProb p (L : Set α)
      = prob p Vf {K ∈ indep Vf 𝓖 | L ⊆ K} := by
  classical
  have hset : {J : Set α | (Hypergraph.ofFinset Vf 𝓖 h𝓖).IsIndep J ∧ (L : Set α) ⊆ J}
      = (fun K : Finset α ↦ (K : Set α)) '' ↑({K ∈ indep Vf 𝓖 | L ⊆ K} : Finset (Finset α)) := by
    ext J
    constructor
    · rintro ⟨hJ, hLJ⟩
      obtain ⟨K, rfl⟩ := exists_coe_of_isIndep h𝓖 hJ
      exact ⟨K, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨(isIndep_ofFinset_coe h𝓖 K).1 hJ, by exact_mod_cast hLJ⟩), rfl⟩
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨hK, hLK⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hK)
      exact ⟨(isIndep_ofFinset_coe h𝓖 K).2 hK, by exact_mod_cast hLK⟩
  rw [Hypergraph.indepProb_def, hset,
    finsum_mem_image (fun _ _ _ _ h ↦ Finset.coe_injective h), finsum_mem_coe_finset, prob_def]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Set.ncard_coe_finset, Hypergraph.vertexSet_ofFinset, ← Finset.coe_sdiff,
    Set.ncard_coe_finset]

end HypergraphContainers

open HypergraphContainers

namespace Hypergraph

private theorem exists_containers_interpolating_raw {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {p δ : ℝ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ δ * S.ncard ≤ p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ 0 < G.indepProb p ∅ ∧
          ∀ L, G.IsIndep L →
            (1 - δ) ^ L.ncard * p ^ L.ncard ≤ G.indepProb p L / G.indepProb p ∅ := by
  classical
  have hp₁ : p < 1 := hpδ.trans_lt hδ
  set V : Finset α := hV.toFinset with hVdef
  have hVcoe : (V : Set α) = V(H) := hV.coe_toFinset
  set toF : Set α → Finset α := fun s ↦ {v ∈ V | v ∈ s} with htoFdef
  have htoF : ∀ s ⊆ V(H), ((toF s : Finset α) : Set α) = s := by
    intro s hs
    ext x
    simp only [htoFdef, Finset.coe_filter, Set.mem_ofPred_eq, ← Finset.mem_coe, hVcoe]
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
    exists_containers_interpolating_finset (V := V) (𝓗₀ := 𝓗₀)
      (fun E hE ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1) hp₀ hpδ hδ
  have hindep : ∀ I ∈ H.indepSets, toF I ⊆ V ∧ ∀ E ∈ 𝓗₀, ¬ E ⊆ toF I := by
    intro I hI
    refine ⟨Finset.filter_subset .., fun E hE hEI ↦ hI.2 _ ((hmem𝓗₀ E).1 hE) ?_⟩
    rw [← htoF I hI.1]
    exact_mod_cast hEI
  refine ⟨(fun S : Finset α ↦ (S : Set α)) '' (𝒮f : Set (Finset α)),
    fun I ↦ ((gf (toF I) : Finset α) : Set α), fun S ↦ ((ff (toF S) : Finset α) : Set α), ?_, ?_⟩
  · intro I hI
    dsimp only
    obtain ⟨hmem, hsub, hsup⟩ := hmain (toF I) (hindep I hI).1 (hindep I hI).2
    refine ⟨⟨gf (toF I), hmem, rfl⟩, (Finset.coe_subset.2 hsub).trans (htoF I hI.1).subset, ?_⟩
    rw [htoFfin _ (hfing _ hmem).1]
    exact (htoF I hI.1).symm.subset.trans (Finset.coe_subset.2 hsup)
  · rintro S ⟨Sf, hSf, rfl⟩
    dsimp only
    obtain ⟨hSV, hfV, hcard, 𝓖, h𝓖sub, h𝓖two, h𝓖cov, h𝓖prob⟩ := hfing Sf hSf
    rw [htoFfin Sf hSV]
    have hzero : ∅ ∉ 𝓖 := fun hmem ↦ by simpa using h𝓖two ∅ hmem
    set G := Hypergraph.ofFinset (ff Sf \ Sf) 𝓖 h𝓖sub with hGdef
    have hprob₀ : G.indepProb p ∅ = prob p (ff Sf \ Sf) (indep (ff Sf \ Sf) 𝓖) := by
      rw [← Finset.coe_empty, indepProb_ofFinset h𝓖sub p ∅,
        Finset.filter_true_of_mem fun _ _ ↦ Finset.empty_subset _]
    have hpos : 0 < G.indepProb p ∅ := by
      rw [hprob₀]
      exact prob_pos hp₀ hp₁ (indep_nonempty hzero)
    refine ⟨by rw [← hVcoe]; exact_mod_cast hSV, by rw [← hVcoe]; exact_mod_cast hfV, ?_,
      G, ?_, ?_, ?_, hpos, ?_⟩
    · rw [Set.ncard_coe_finset, ← hVcoe, Set.ncard_coe_finset]
      exact hcard
    · rw [hGdef, Hypergraph.vertexSet_ofFinset, Finset.coe_sdiff]
    · intro e he
      obtain ⟨E, hE, rfl⟩ := Hypergraph.mem_edgeSet_ofFinset.1 he
      rw [Set.ncard_coe_finset]
      exact h𝓖two E hE
    · intro e he
      have heV := Hypergraph.subset_vertexSet_of_mem_edgeSet he.1
      rw [← htoF e heV] at he ⊢
      obtain ⟨E, hE, hEe⟩ := h𝓖cov (toF e) ((hmem𝓗₀ _).2 he.1) (Finset.coe_subset.1 he.2)
      exact ⟨(E : Set α), Hypergraph.mem_edgeSet_ofFinset.2 ⟨E, hE, rfl⟩, by exact_mod_cast hEe⟩
    · intro L hL
      obtain ⟨Lf, rfl⟩ := exists_coe_of_isIndep h𝓖sub hL
      rw [le_div_iff₀ hpos, indepProb_ofFinset h𝓖sub p Lf, hprob₀, Set.ncard_coe_finset]
      exact h𝓖prob Lf ((isIndep_ofFinset_coe h𝓖sub Lf).1 hL)

/-- **The interpolating hypergraph container lemma** (Theorem E).

Let `H` be a hypergraph with a finite vertex set `V`. For all reals `0 < p ≤ δ < 1` there are a
family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` satisfies `δ|S| ≤ p|V|`, i.e. has at most `p|V|/δ` elements;
* for every `S ∈ 𝒮`, writing `C = f S`, there is a hypergraph `G` with vertex set `C \ S`, all of
  whose edges have at least two vertices, that covers `H[C]` and satisfies
  `ℙ(L ⊆ (C \ S)_p | (C \ S)_p ∈ ℐ(G)) ≥ (1 - δ) ^ |L| * p ^ |L|` for every `L ∈ ℐ(G)`.

This simultaneously strengthens the cover container lemma (Theorem A) and the hardcore container
lemma (Theorem B): the hypergraph `G` witnesses both a small cover of `H[C]` and a lower bound on
the probability that the random subset of the container is independent. -/
theorem exists_containers_interpolating {α : Type*} {H : Hypergraph α} (hV : V(H).Finite)
    {p δ : ℝ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      δ * S.ncard ≤ p * V(H).ncard ∧
      ∃ G : Hypergraph α, V(G) = F.container S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
        G.Covers (H.induce (F.container S)) ∧ 0 < G.indepProb p ∅ ∧
        ∀ L, G.IsIndep L →
          (1 - δ) ^ L.ncard * p ^ L.ncard ≤ G.indepProb p L / G.indepProb p ∅ := by
  obtain ⟨𝒮, g, f, hmain, hrest⟩ := exists_containers_interpolating_raw hV hp₀ hpδ hδ
  exact ⟨{
    fingerprints := 𝒮
    fingerprint := g
    fingerprint_subset_vertexSet := fun S hS ↦ (hrest S hS).1
    fingerprint_mem := fun I hI ↦ (hmain I hI).1
    fingerprint_subset := fun I hI ↦ (hmain I hI).2.1
    container := f
    container_subset_vertexSet := fun S hS ↦ (hrest S hS).2.1
    subset_container := fun I hI ↦ (hmain I hI).2.2
  }, fun S hS ↦ (hrest S hS).2.2⟩

/-- `Hypergraph.exists_containers_interpolating`, stated with Mathlib's `Hypergraph` API alone. -/
theorem exists_fingerprints_containers_interpolating {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {p δ : ℝ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ δ * S.ncard ≤ p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∀ L ⊆ V(G), (∀ e ∈ E(G), ¬ e ⊆ L) →
            (1 - δ) ^ L.ncard * p ^ L.ncard ≤
              (∑ᶠ J ∈ {J | J ⊆ V(G) ∧ (∀ e ∈ E(G), ¬ e ⊆ J) ∧ L ⊆ J},
                p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard) /
              ∑ᶠ J ∈ {J | J ⊆ V(G) ∧ ∀ e ∈ E(G), ¬ e ⊆ J},
                p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard := by
  obtain ⟨F, hF⟩ := exists_containers_interpolating hV hp₀ hpδ hδ
  refine ⟨F.fingerprints, F.fingerprint, F.container, ?_, ?_⟩
  · intro I hIV hI
    exact ⟨F.fingerprint_mem I ⟨hIV, hI⟩, F.sandwich ⟨hIV, hI⟩⟩
  · intro S hS
    obtain ⟨hcard, G, hGV, hG2, hGcov, -, hGprob⟩ := hF S hS
    refine ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hcard, G, hGV,
      hG2, fun e he hsub ↦ hGcov e ⟨he, hsub⟩, ?_⟩
    intro L hLV hL
    simpa [indepProb, IsIndep, and_assoc] using hGprob L ⟨hLV, hL⟩

end Hypergraph
