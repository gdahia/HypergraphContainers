/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Analysis.Convex.SpecificFunctions.Basic
import HypergraphContainers.Hypergraph.RandomSet
import HypergraphContainers.Probability.Distributions.SetBernoulli

/-!
# The interpolating container algorithm of Campos and Samotij

This file implements and analyses the algorithm behind the container lemma that interpolates
between the cover and the hardcore container lemmas (Theorem E) of Campos and Samotij, *Towards an
optimal hypergraph container lemma*, Combinatorica 46, article 24 (2026).

Let `H` be a hypergraph with a finite vertex set and let `I` be an independent set of `H`. The
algorithm builds a sequence of states `(Gᵢ, Sᵢ)`, where `Sᵢ ⊆ I` is the fingerprint and `Gᵢ` is a
hypergraph on `V(H) \ Sᵢ` that covers `H`. At each round it looks for a set `L`, independent in
`Gᵢ`, that the `p`-random subset `W_p` of `V(Gᵢ)` is unusually unlikely to contain given that it is
independent in `Gᵢ`, that is, with `ℙ(L ⊆ W_p | W_p ∈ ℐ(Gᵢ)) < (1 - δ) ^ #L * p ^ #L`. If `L ⊆ I`,
then `L` joins the fingerprint and `Gᵢ₊₁ = ∂*_L Gᵢ`; otherwise `L` becomes an edge. The algorithm
stops when no such `L` exists. Each round removes `L` from `ℐ(Gᵢ)`, so the algorithm stops.

Campos and Samotij ask for `L` to be minimal among the admissible sets. Minimality is used nowhere
in the analysis, so the algorithm below selects an arbitrary admissible set.

## Main definitions

* `HypergraphContainers.Interpolating.Selectable p δ G L`: the set `L` may be selected at a round
  whose hypergraph is `G`.
* `HypergraphContainers.Interpolating.step p δ I` is one round of the algorithm and
  `HypergraphContainers.Interpolating.run p δ I H i` is the state after `i` rounds.
* `HypergraphContainers.Interpolating.RunInv p δ H I` collects the invariants of the state.
* `HypergraphContainers.Interpolating.container G S`: the container of the state `(G, S)`.

## Main statements

* `HypergraphContainers.Interpolating.exists_fingerprints_containers`: Theorem E for hypergraphs on
  a countable type, with the probabilities written through `setBer` and the fingerprint bound
  `δ * #S ≤ p * (#(V(H) \ C) + δ * #C)` of Theorem B.1 of Campos and Cheng.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Hypergraph

variable {α : Type*}

/-- The hypergraph obtained from `G` by adding the edge `L`, on the vertex set `V(G) ∪ L`. -/
@[simps]
def insertEdge (G : Hypergraph α) (L : Set α) : Hypergraph α where
  vertexSet := V(G) ∪ L
  edgeSet := insert L E(G)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e (rfl | he)
    · exact subset_union_right
    · exact (subset_vertexSet_of_mem_edgeSet he).trans subset_union_left

/-- The hypergraph `∂*_L G` covers `G`. -/
lemma sdiff_covers (G : Hypergraph α) (L : Set α) : (G.sdiff L).Covers G :=
  fun e he ↦ ⟨e \ L, ⟨e, he, rfl⟩, sdiff_subset⟩

/-- A hypergraph with an extra edge covers the original one. -/
lemma insertEdge_covers (G : Hypergraph α) (L : Set α) : (G.insertEdge L).Covers G :=
  fun e he ↦ ⟨e, .inr he, subset_rfl⟩

/-- An independent set of `G` contains no vertex `v` with `{v} ∈ E(G)`. -/
lemma IsIndep.subset_diff_setOf_singleton_mem {G : Hypergraph α} {J : Set α} (hJ : G.IsIndep J) :
    J ⊆ V(G) \ {v | {v} ∈ E(G)} :=
  fun _ hv ↦ ⟨hJ.subset_vertexSet hv, fun hvE ↦ hJ.not_subset hvE (singleton_subset_iff.2 hv)⟩

/-- If every independent set of `G` lies in `W ⊆ V(G)`, then `G[W]` has the same independent sets as
`G`. -/
lemma indepSets_induce_of_subset {G : Hypergraph α} {W : Set α} (hW : W ⊆ V(G))
    (h : ∀ J ∈ G.indepSets, J ⊆ W) : (G.induce W).indepSets = G.indepSets := by
  ext K
  refine ⟨fun ⟨hKW, hK⟩ ↦ ⟨hKW.trans hW, fun e he heK ↦ hK e ⟨he, heK.trans hKW⟩ heK⟩,
    fun hK ↦ ⟨h K hK, fun e he ↦ hK.not_subset he.1⟩⟩

/-- If `∅` is not an edge of `G`, then the `p`-random subset of `V(G)` is independent with
probability at least `(1 - p) ^ #V(G)`, the probability that it is empty. -/
lemma one_sub_pow_le_setBernoulli_real_indepSets [Countable α] {G : Hypergraph α}
    (hV : V(G).Finite) (h : ∅ ∉ E(G)) (p : unitInterval) :
    (1 - p : ℝ) ^ V(G).ncard ≤ setBer(V(G), p).real G.indepSets := by
  have h₀ : G.IsIndep ∅ := ⟨empty_subset _, fun e he he₀ ↦ h (subset_empty_iff.1 he₀ ▸ he)⟩
  calc (1 - p : ℝ) ^ V(G).ncard = setBer(V(G), p).real {∅} := by
        simp [setBernoulli_real_singleton p (empty_subset _) hV]
    _ ≤ _ := measureReal_mono (singleton_subset_iff.2 h₀)

end Hypergraph

namespace HypergraphContainers.Interpolating

open Hypergraph

variable {α : Type*} (p : unitInterval) (δ : ℝ) {G H : Hypergraph α} {I L S : Set α}

/-- A set `L` that the algorithm may select at a round whose hypergraph is `G`: it is independent in
`G`, and the `p`-random subset of `V(G)` contains it with conditional probability less than
`(1 - δ) ^ #L * p ^ #L`, given that it is independent. The inequality between conditional
probabilities is written multiplicatively. -/
def Selectable (G : Hypergraph α) (L : Set α) : Prop :=
  G.IsIndep L ∧ setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J} <
    (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets

/-- The algorithm stops when no set is selectable. -/
def Stopped (G : Hypergraph α) : Prop :=
  ∀ L, ¬Selectable p δ G L

/-- The set selected at a round whose hypergraph is `G`, and junk if the algorithm has stopped. -/
noncomputable def pivot (G : Hypergraph α) : Set α :=
  Classical.epsilon (Selectable p δ G)

open scoped Classical in
/-- One round of the algorithm on input `I`, with state `(G, S)`. If the selected set `L` is
contained in `I`, then it joins the fingerprint and is removed from the vertices and the edges of
`G`; otherwise it becomes an edge. Once the algorithm has stopped the state no longer changes. -/
noncomputable def step (I : Set α) (st : Hypergraph α × Set α) : Hypergraph α × Set α :=
  if Stopped p δ st.1 then st
  else if pivot p δ st.1 ⊆ I then (st.1.sdiff (pivot p δ st.1), st.2 ∪ pivot p δ st.1)
  else (st.1.insertEdge (pivot p δ st.1), st.2)

/-- The state of the algorithm after `i` rounds on input `I`, starting from `(H, ∅)`. -/
noncomputable def run (I : Set α) (H : Hypergraph α) (i : ℕ) : Hypergraph α × Set α :=
  (step p δ I)^[i] (H, ∅)

/-- The container of the state `(G, S)`: the fingerprint `S` together with the vertices `v` of `G`
with `{v} ∉ E(G)`. -/
def container (G : Hypergraph α) (S : Set α) : Set α :=
  S ∪ (V(G) \ {v | {v} ∈ E(G)})

/-- The invariants of the state `(G, S)` of the algorithm on input `I`. -/
structure RunInv (H : Hypergraph α) (I : Set α) (st : Hypergraph α × Set α) : Prop where
  /-- The vertices of `G` are those of `H` outside the fingerprint. -/
  vertexSet_eq : V(st.1) = V(H) \ st.2
  /-- The empty set is not an edge. -/
  empty_notMem : ∅ ∉ E(st.1)
  /-- The hypergraph covers `H`. -/
  covers : st.1.Covers H
  /-- The fingerprint is contained in the input. -/
  subset : st.2 ⊆ I
  /-- The input outside the fingerprint is independent. -/
  isIndep : st.1.IsIndep (I \ st.2)
  /-- Every vertex of the fingerprint costs a factor of `1 - δ` in the probability that the
  `p`-random subset of `V(G)` is independent. -/
  setBernoulli_real_le : setBer(V(st.1), p).real st.1.indepSets ≤ (1 - δ) ^ st.2.ncard

variable {p δ}

lemma selectable_pivot (h : ¬Stopped p δ G) : Selectable p δ G (pivot p δ G) := by
  obtain ⟨L, hL⟩ := not_forall_not.1 h
  exact Classical.epsilon_spec ⟨L, hL⟩

/-- A selectable set is nonempty: for `L = ∅` the defining inequality reads `x < x`. -/
lemma Selectable.nonempty (h : Selectable p δ G L) : L.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have h' := h.2
  simp only [empty_subset, and_true, ofPred_mem_eq, ncard_empty, pow_zero, one_mul] at h'
  exact h'.false

@[simp]
lemma run_zero (I : Set α) (H : Hypergraph α) : run p δ I H 0 = (H, ∅) := rfl

lemma run_succ (I : Set α) (H : Hypergraph α) (i : ℕ) :
    run p δ I H (i + 1) = step p δ I (run p δ I H i) :=
  Function.iterate_succ_apply' _ _ _

lemma step_of_stopped {st : Hypergraph α × Set α} (I : Set α) (h : Stopped p δ st.1) :
    step p δ I st = st :=
  ite_eq_left h

/-! ### The invariants -/

namespace RunInv

variable {st : Hypergraph α × Set α}

/-- **The invariants are preserved by a round of the algorithm.** -/
lemma step [Countable α] (hV : V(H).Finite) (hIV : I ⊆ V(H)) (hp₀ : 0 < p) (hδ : δ < 1)
    (h : RunInv p δ H I st) : RunInv p δ H I (step p δ I st) := by
  obtain ⟨G, S⟩ := st
  by_cases hstop : Stopped p δ G
  · rwa [step_of_stopped I hstop]
  obtain ⟨hL, hLprob⟩ := selectable_pivot hstop
  have hLne := (selectable_pivot hstop).nonempty
  set L := pivot p δ G
  have hLV : L ⊆ V(G) := hL.subset_vertexSet
  have hLS : Disjoint L S := (subset_sdiff.1 (h.vertexSet_eq ▸ hLV)).2
  have hGV : V(G).Finite := h.vertexSet_eq ▸ hV.sdiff
  rw [Interpolating.step, ite_eq_right hstop]
  split_ifs with hLI
  · refine ⟨?_, ?_, (G.sdiff_covers L).trans h.covers, union_subset h.subset hLI, ?_, ?_⟩
    · rw [sdiff_vertexSet, h.vertexSet_eq, sdiff_sdiff]
    · rintro ⟨e, he, heL⟩
      exact hL.not_subset he (sdiff_eq_empty.1 heL)
    · refine (isIndep_sdiff_iff hLV).2 ⟨disjoint_sdiff_left.mono_right subset_union_right, ?_⟩
      rw [(by grind : I \ (S ∪ L) ∪ L = I \ S)]
      exact h.isIndep
    · have hS : S.Finite := hV.subset (h.subset.trans hIV)
      have hp : (0 : ℝ) < p := hp₀
      rw [ncard_union_eq hLS.symm hS (hGV.subset hLV), pow_add]
      refine le_of_mul_le_mul_left ?_ (pow_pos hp L.ncard)
      rw [sdiff_vertexSet, ← setBernoulli_real_sep_indepSets_eq_pow_mul hGV hLV]
      calc _ ≤ (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets := hLprob.le
        _ ≤ (1 - δ) ^ L.ncard * p ^ L.ncard * (1 - δ) ^ S.ncard :=
          mul_le_mul_of_nonneg_left h.setBernoulli_real_le
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hp.le _))
        _ = _ := by ring
  · refine ⟨?_, ?_, (G.insertEdge_covers L).trans h.covers, h.subset, ?_, ?_⟩
    · rw [insertEdge_vertexSet, union_eq_left.2 hLV, h.vertexSet_eq]
    · rintro (h₀ | h₀)
      exacts [hLne.ne_empty h₀.symm, h.empty_notMem h₀]
    · refine ⟨h.isIndep.subset_vertexSet.trans subset_union_left, ?_⟩
      rintro e (rfl | he) heI
      exacts [hLI (heI.trans sdiff_subset), h.isIndep.not_subset he heI]
    · rw [insertEdge_vertexSet, union_eq_left.2 hLV]
      exact ((G.insertEdge_covers L).setBernoulli_real_indepSets_le p).trans
        h.setBernoulli_real_le

end RunInv

/-- The initial state satisfies the invariants. -/
lemma runInv_init (hI : H.IsIndep I) : RunInv p δ H I (H, ∅) where
  vertexSet_eq := sdiff_empty.symm
  empty_notMem h₀ := hI.not_subset h₀ (empty_subset I)
  covers := .refl H
  subset := empty_subset I
  isIndep := by rwa [sdiff_empty]
  setBernoulli_real_le := by simp

/-- The invariants hold throughout the run. -/
lemma runInv_run [Countable α] (hV : V(H).Finite) (hI : H.IsIndep I) (hp₀ : 0 < p) (hδ : δ < 1)
    (i : ℕ) : RunInv p δ H I (run p δ I H i) := by
  induction i with
  | zero => exact runInv_init hI
  | succ i ih =>
    rw [run_succ]
    exact ih.step hV hI.subset_vertexSet hp₀ hδ

/-! ### Termination -/

variable {st : Hypergraph α × Set α}

/-- A round does not add vertices. -/
lemma vertexSet_step_subset (I : Set α) : V((step p δ I st).1) ⊆ V(st.1) := by
  rw [step]
  split_ifs with hstop hLI
  · exact subset_rfl
  · exact sdiff_subset
  · exact union_subset subset_rfl (selectable_pivot hstop).1.subset_vertexSet

lemma vertexSet_run_subset (I : Set α) (H : Hypergraph α) (i : ℕ) :
    V((run p δ I H i).1) ⊆ V(H) := by
  induction i with
  | zero => exact subset_rfl
  | succ i ih =>
    rw [run_succ]
    exact (vertexSet_step_subset I).trans ih

/-- **Termination.** A round that does not stop removes the selected set from the family of
independent sets. -/
lemma indepSets_step_ssubset (I : Set α) (hstop : ¬Stopped p δ st.1) :
    (step p δ I st).1.indepSets ⊂ st.1.indepSets := by
  obtain ⟨hL, -⟩ := selectable_pivot hstop
  have hLne := (selectable_pivot hstop).nonempty
  rw [step, ite_eq_right hstop]
  split_ifs with hLI
  · refine ssubset_iff_of_subset (fun J hJ ↦ ?_) |>.2 ⟨_, hL, fun hL' ↦ ?_⟩
    · exact ((isIndep_sdiff_iff hL.subset_vertexSet).1 hJ).2.mono subset_union_left
    · obtain ⟨v, hv⟩ := hLne
      exact (hL'.1 hv).2 hv
  · refine ssubset_iff_of_subset (fun J hJ ↦ ?_) |>.2 ⟨_, hL, fun hL' ↦ ?_⟩
    · exact (insertEdge_covers _ _).isIndep hJ
        (hJ.1.trans (union_subset subset_rfl hL.subset_vertexSet))
    · exact hL'.not_subset (mem_insert _ _) subset_rfl

/-- Once the algorithm has stopped the state no longer changes. -/
lemma run_eq_of_stopped {i j : ℕ} (h : Stopped p δ (run p δ I H i).1) (hij : i ≤ j) :
    run p δ I H j = run p δ I H i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => rw [run_succ, ih, step_of_stopped I h]

/-- The fingerprint only grows. -/
lemma run_snd_mono (I : Set α) (H : Hypergraph α) {i j : ℕ} (hij : i ≤ j) :
    (run p δ I H i).2 ⊆ (run p δ I H j).2 := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih =>
    refine ih.trans ?_
    rw [run_succ, step]
    split_ifs
    exacts [subset_rfl, subset_union_left, subset_rfl]

/-- **The algorithm stops after at most `#𝒫 V(H)` rounds.** -/
lemma stopped_run (hV : V(H).Finite) (I : Set α) :
    Stopped p δ (run p δ I H (𝒫 V(H)).ncard).1 := by
  by_contra hcon
  have hnot (j : ℕ) (hj : j ≤ (𝒫 V(H)).ncard) : ¬Stopped p δ (run p δ I H j).1 := by
    intro hstop
    rw [run_eq_of_stopped hstop hj] at hcon
    exact hcon hstop
  have hfin (j : ℕ) : (run p δ I H j).1.indepSets.Finite :=
    hV.finite_subsets.subset fun J hJ ↦ hJ.1.trans (vertexSet_run_subset I H j)
  have hshrink (i : ℕ) (hi : i ≤ (𝒫 V(H)).ncard) :
      (run p δ I H i).1.indepSets.ncard + i ≤ H.indepSets.ncard := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt := ncard_lt_ncard (indepSets_step_ssubset I (hnot i (by omega))) (hfin i)
      rw [← run_succ] at hlt
      grind
  have hpos := (ncard_pos (hfin (𝒫 V(H)).ncard)).2 ⟨_, (selectable_pivot hcon).1⟩
  have : H.indepSets.ncard ≤ (𝒫 V(H)).ncard := ncard_le_ncard (fun J hJ ↦ hJ.1) hV.finite_subsets
  grind

/-- **The container depends on the input only through the fingerprint.** -/
lemma run_congr [Countable α] (hV : V(H).Finite) (hp₀ : 0 < p) (hδ : δ < 1) {I' : Set α}
    (hI : H.IsIndep I) (hI' : H.IsIndep I')
    (hS : (run p δ I H (𝒫 V(H)).ncard).2 = (run p δ I' H (𝒫 V(H)).ncard).2) (i : ℕ) :
    run p δ I H i = run p δ I' H i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run_succ, run_succ, ih]
    by_cases hstop : Stopped p δ (run p δ I' H i).1
    · rw [step_of_stopped I hstop, step_of_stopped I' hstop]
    have hi : i + 1 ≤ (𝒫 V(H)).ncard := by
      by_contra hge
      rw [run_eq_of_stopped (stopped_run hV I') (by omega)] at hstop
      exact hstop (stopped_run hV I')
    have hpiv {I₁ I₂ : Set α} (hI₂ : H.IsIndep I₂) (hrun : run p δ I₁ H i = run p δ I' H i)
        (hS' : (run p δ I₁ H (𝒫 V(H)).ncard).2 = (run p δ I₂ H (𝒫 V(H)).ncard).2)
        (h : pivot p δ (run p δ I' H i).1 ⊆ I₁) : pivot p δ (run p δ I' H i).1 ⊆ I₂ := by
      have hmem : pivot p δ (run p δ I' H i).1 ⊆ (run p δ I₁ H (i + 1)).2 := by
        rw [run_succ, hrun, step, ite_eq_right hstop, ite_eq_left h]
        exact subset_union_right
      exact (hmem.trans (run_snd_mono I₁ H hi)).trans
        (hS' ▸ (runInv_run hV hI₂ hp₀ hδ _).subset)
    rw [step, step, ite_eq_right hstop, ite_eq_right hstop]
    by_cases hLI : pivot p δ (run p δ I' H i).1 ⊆ I'
    · rw [ite_eq_left (hpiv hI rfl hS.symm hLI), ite_eq_left hLI]
    · rw [ite_eq_right (mt (hpiv hI' ih hS) hLI), ite_eq_right hLI]

/-! ### The container and its cover -/

namespace RunInv

variable {G : Hypergraph α}

lemma disjoint_vertexSet (h : RunInv p δ H I (G, S)) : Disjoint V(G) S :=
  h.vertexSet_eq ▸ disjoint_sdiff_left

lemma container_sdiff (h : RunInv p δ H I (G, S)) :
    container G S \ S = V(G) \ {v | {v} ∈ E(G)} := by
  rw [container, union_sdiff_left, sdiff_eq_left.2 (h.disjoint_vertexSet.mono_left sdiff_subset)]

lemma subset_container (h : RunInv p δ H I (G, S)) : I ⊆ container G S := by
  intro v hv
  by_cases hvS : v ∈ S
  · exact .inl hvS
  · exact .inr (h.isIndep.subset_diff_setOf_singleton_mem ⟨hv, hvS⟩)

lemma container_subset (hIV : I ⊆ V(H)) (h : RunInv p δ H I (G, S)) : container G S ⊆ V(H) :=
  union_subset (h.subset.trans hIV) (sdiff_subset.trans (h.vertexSet_eq ▸ sdiff_subset))

/-- The cover `G[C \ S]` covers `H[C]`, where `C` is the container. -/
lemma covers_induce (h : RunInv p δ H I (G, S)) :
    (G.induce (container G S \ S)).Covers (H.induce (container G S)) := by
  rintro f ⟨hf, hfC⟩
  obtain ⟨e, he, hef⟩ := h.covers f hf
  refine ⟨e, ⟨he, ?_⟩, hef⟩
  rw [subset_sdiff]
  exact ⟨hef.trans hfC, h.disjoint_vertexSet.mono_left (subset_vertexSet_of_mem_edgeSet he)⟩

/-- Every edge of the cover has at least two vertices: it is nonempty, and its vertices are not
loops. -/
lemma two_le_ncard (hV : V(H).Finite) (h : RunInv p δ H I (G, S)) {e : Set α}
    (he : e ∈ E(G.induce (container G S \ S))) : 2 ≤ e.ncard := by
  obtain ⟨he, heC⟩ := he
  rw [h.container_sdiff] at heC
  have hef : e.Finite :=
    hV.subset ((subset_vertexSet_of_mem_edgeSet he).trans (h.vertexSet_eq ▸ sdiff_subset))
  by_contra hcard
  obtain h₀ | h₁ : e.ncard = 0 ∨ e.ncard = 1 := by omega
  · exact h.empty_notMem ((ncard_eq_zero hef).1 h₀ ▸ he)
  · obtain ⟨v, rfl⟩ := ncard_eq_one.1 h₁
    exact (heC (mem_singleton v)).2 he

/-- **The defining property of the cover.** Once the algorithm has stopped, every independent set
`L` of the cover `G[C \ S]` is contained in the `p`-random subset of `C \ S` with conditional
probability at least `(1 - δ) ^ #L * p ^ #L`, given that the random subset is independent. -/
lemma setBernoulli_real_le_of_stopped [Countable α] (hV : V(H).Finite) (hp₁ : (p : ℝ) < 1)
    (h : RunInv p δ H I (G, S)) (hstop : Stopped p δ G) {L : Set α}
    (hL : (G.induce (container G S \ S)).IsIndep L) :
    (1 - δ) ^ L.ncard * p ^ L.ncard *
        setBer(container G S \ S, p).real (G.induce (container G S \ S)).indepSets ≤
      setBer(container G S \ S, p).real
        {J ∈ (G.induce (container G S \ S)).indepSets | L ⊆ J} := by
  have hGV : V(G).Finite := hV.subset (h.vertexSet_eq ▸ sdiff_subset)
  rw [h.container_sdiff] at hL ⊢
  have hW : V(G) \ {v | {v} ∈ E(G)} ⊆ V(G) := sdiff_subset
  have hind := indepSets_induce_of_subset hW fun J hJ ↦ IsIndep.subset_diff_setOf_singleton_mem hJ
  rw [← mem_indepSets, hind] at hL
  rw [hind]
  have hstop' := not_lt.1 fun hlt ↦ hstop L ⟨hL, hlt⟩
  rw [setBernoulli_real_eq_pow_mul hGV hW (𝓐 := G.indepSets)
      (fun J hJ ↦ hJ.subset_diff_setOf_singleton_mem),
    setBernoulli_real_eq_pow_mul hGV hW (𝓐 := {J ∈ G.indepSets | L ⊆ J})
      (fun J hJ ↦ hJ.1.subset_diff_setOf_singleton_mem)] at hstop'
  have hc : (0 : ℝ) < (1 - p) ^ (V(G) \ (V(G) \ {v | {v} ∈ E(G)})).ncard :=
    pow_pos (by linarith) _
  nlinarith

/-- The vertices of `H` outside the container are the vertices of `G` outside the cover. -/
private lemma sdiff_container (h : RunInv p δ H I (G, S)) :
    V(H) \ container G S = V(G) \ (container G S \ S) := by
  rw [h.container_sdiff, container, ← sdiff_sdiff, ← h.vertexSet_eq]

/-- Once the algorithm has stopped, `ℙ(W_p ∈ ℐ(G))` is at least
`(1 - p) ^ (#(V(H) \ C) + δ * #(C \ S))`, where `W_p` is the `p`-random subset of `V(G)` and `C` is
the container: `W_p` avoids the vertices of `G` outside `C \ S`, and by the defining property of the
cover and Proposition 2.2 it is independent in `G[C \ S]` with probability at least
`(1 - p) ^ (δ * #(C \ S))`. -/
private lemma mul_log_one_sub_le_log_setBernoulli_real [Countable α] (hV : V(H).Finite)
    (hp₀ : 0 < p) (hp₁ : (p : ℝ) < 1) (h : RunInv p δ H I (G, S)) (hstop : Stopped p δ G) :
    ((V(H) \ container G S).ncard + δ * (container G S \ S).ncard) * Real.log (1 - p) ≤
      Real.log (setBer(V(G), p).real G.indepSets) := by
  have hGV : V(G).Finite := hV.subset (h.vertexSet_eq ▸ sdiff_subset)
  have hW : container G S \ S ⊆ V(G) := h.container_sdiff ▸ sdiff_subset
  have hind := indepSets_induce_of_subset hW fun J hJ ↦
    h.container_sdiff ▸ hJ.subset_diff_setOf_singleton_mem
  have hlow := mul_log_one_sub_le_log_setBernoulli_real_indepSets
    (H := G.induce (container G S \ S)) (hGV.subset hW) hp₀ hp₁
    (fun e he ↦ h.two_le_ncard hV he) fun L hL ↦ h.setBernoulli_real_le_of_stopped hV hp₁ hstop hL
  have hpos := (pow_pos (sub_pos.2 hp₁) _).trans_le (one_sub_pow_le_setBernoulli_real_indepSets
    (G := G.induce (container G S \ S)) (hGV.subset hW)
    (fun h₀ ↦ by simpa using h.two_le_ncard hV h₀) p)
  rw [hind, induce_vertexSet] at hlow hpos
  rw [setBernoulli_real_eq_pow_mul hGV hW (fun J hJ ↦ h.container_sdiff ▸
      IsIndep.subset_diff_setOf_singleton_mem hJ) p, Real.log_mul (by positivity) hpos.ne',
    Real.log_pow, h.sdiff_container, add_mul]
  linarith

/-- **The fingerprint is small compared with the vertices outside the container.** Once the
algorithm has stopped, `δ * #S ≤ p * (#(V(H) \ C) + δ * #C)`, where `C` is the container. Every
vertex of `S` costs a factor of `1 - δ` in `ℙ(W_p ∈ ℐ(G))`, while this probability is at least
`(1 - p) ^ (#(V(H) \ C) + δ * #C)`. -/
private lemma mul_ncard_le [Countable α] (hV : V(H).Finite) (hIV : I ⊆ V(H)) (hp₀ : 0 < p)
    (hpδ : p ≤ δ) (hδ : δ < 1) (h : RunInv p δ H I (G, S)) (hstop : Stopped p δ G) :
    δ * S.ncard ≤ p * ((V(H) \ container G S).ncard + δ * (container G S).ncard) := by
  have hp₁ : (p : ℝ) < 1 := hpδ.trans_lt hδ
  have hδ₀ : 0 < δ := (unitInterval.coe_pos.2 hp₀).trans_le hpδ
  have hGV : V(G).Finite := hV.subset (h.vertexSet_eq ▸ sdiff_subset)
  have hZ := (pow_pos (sub_pos.2 hp₁) _).trans_le
    (one_sub_pow_le_setBernoulli_real_indepSets hGV h.empty_notMem p)
  have hup := Real.log_le_log hZ h.setBernoulli_real_le
  rw [Real.log_pow] at hup
  grw [← ncard_le_ncard (sdiff_subset : container G S \ S ⊆ container G S)
    (hV.subset (h.container_subset hIV))]
  · exact mul_le_mul_of_mul_log_one_sub_le_mul_log_one_sub hp₀ hpδ hδ (by positivity)
      ((h.mul_log_one_sub_le_log_setBernoulli_real hV hp₀ hp₁ hstop).trans hup)
  · exact unitInterval.nonneg p

end RunInv

/-! ### The container lemma -/

/-- **The interpolating container lemma** (Theorem E) for a hypergraph `H` on a countable type with
a finite vertex set. For `0 < p ≤ δ < 1`, the independent sets of `H` admit fingerprints `S` with
`δ * #S ≤ p * (#(V(H) \ C) + δ * #C)`, where `C` is the container of `S`, such that `C` carries a
hypergraph `G` on `C \ S`, all of whose edges have at least two vertices, that covers `H[C]` and for
which the `p`-random subset of `C \ S` contains each independent set `L` of `G` with conditional
probability at least `(1 - δ) ^ #L * p ^ #L`, given that it is independent.

The bound on `#S` is that of Campos and Cheng, *Containers meets Park–Pham*, arXiv:2612.07914
(2026), Theorem B.1. It implies the bound `δ * #S ≤ p * #V(H)` of Campos and Samotij. -/
theorem exists_fingerprints_containers [Countable α] (hV : V(H).Finite) (hp₀ : 0 < p)
    (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        δ * S.ncard ≤ p * ((V(H) \ f S).ncard + δ * (f S).ncard) ∧
        ∃ G : Hypergraph α, V(G) = f S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ ∀ L, G.IsIndep L →
            (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
              setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J} := by
  classical
  set N := (𝒫 V(H)).ncard
  set g : Set α → Set α := fun I ↦ (run p δ I H N).2
  set f : Set α → Set α := fun S ↦
    if h : ∃ I, H.IsIndep I ∧ g I = S then container (run p δ h.choose H N).1 S else ∅
  have hrun {I : Set α} (hI : H.IsIndep I) := runInv_run hV hI hp₀ hδ N
  have hf {I : Set α} (hI : H.IsIndep I) : f (g I) = container (run p δ I H N).1 (g I) := by
    have hex : ∃ I', H.IsIndep I' ∧ g I' = g I := ⟨I, hI, rfl⟩
    simp only [f, dite_eq_left hex]
    rw [run_congr hV hp₀ hδ hex.choose_spec.1 hI hex.choose_spec.2 N]
  refine ⟨g '' H.indepSets, g, f, fun I hI ↦ ⟨mem_image_of_mem g hI, (hrun hI).subset, ?_⟩, ?_⟩
  · rw [hf hI]
    exact (hrun hI).subset_container
  · rintro _ ⟨I, hI, rfl⟩
    rw [hf hI]
    have h := hrun hI
    have hIV : I ⊆ V(H) := IsIndep.subset_vertexSet hI
    refine ⟨h.subset.trans hIV, h.container_subset hIV,
      h.mul_ncard_le hV hIV hp₀ hpδ hδ (stopped_run hV I), _, rfl,
      fun e he ↦ h.two_le_ncard hV he, h.covers_induce,
      fun L hL ↦ h.setBernoulli_real_le_of_stopped hV (hpδ.trans_lt hδ) (stopped_run hV I) hL⟩

end HypergraphContainers.Interpolating
