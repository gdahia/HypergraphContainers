/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Container
import HypergraphContainers.Interrogation
import HypergraphContainers.Weight

/-!
# The container algorithm of Campos and Samotij

This file implements and analyses the algorithm behind the cover container lemma (Theorem A) of
Campos and Samotij, *Towards an optimal hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)).

Everything happens inside a finite vertex set `V`, and hypergraphs are represented by terms of type
`Finset (Finset α)`. Starting from an `r`-uniform family `𝓗₀` and an independent set `I`, the
algorithm produces a decreasing sequence of "current" families `𝓗ᵢ`, each covering `𝓗₀`, together
with fingerprints `Sᵢ ⊆ I`. It stops as soon as the edges of `𝓗ᵢ` with at least two vertices have
`p`-weight at most `p|Cᵢ|`, where `Cᵢ` is the set of vertices `v` with `{v} ∉ 𝓗ᵢ`.

## Main definitions

* `HypergraphContainers.Params` bundles the vertex set `V`, the uniformity `r` and the
  probability `p`.
* `P.step I` is one round of the algorithm and `P.run I 𝓗₀ i` is the state after `i` rounds;
  `P.interrogation` presents them as a `HypergraphContainers.Interrogation`, which is where the
  determinacy of the run comes from.
* `P.Inv` collects the structural invariants that each `𝓗ᵢ` satisfies.
-/

open Finset

namespace HypergraphContainers

variable {α : Type*}

/-- The family `𝓗^{>1}` of edges of `𝓗` with at least two vertices. -/
def bigEdges (𝓗 : Finset (Finset α)) : Finset (Finset α) := {E ∈ 𝓗 | 2 ≤ E.card}

/-- The family `𝓗^{<r}` of edges of `𝓗` with fewer than `r` vertices. -/
def smallEdges (r : ℕ) (𝓗 : Finset (Finset α)) : Finset (Finset α) := {E ∈ 𝓗 | E.card < r}

@[simp]
lemma mem_bigEdges {𝓗 : Finset (Finset α)} {E : Finset α} :
    E ∈ bigEdges 𝓗 ↔ E ∈ 𝓗 ∧ 2 ≤ E.card := Finset.mem_filter

@[simp]
lemma mem_smallEdges {r : ℕ} {𝓗 : Finset (Finset α)} {E : Finset α} :
    E ∈ smallEdges r 𝓗 ↔ E ∈ 𝓗 ∧ E.card < r := Finset.mem_filter

lemma bigEdges_subset (𝓗 : Finset (Finset α)) : bigEdges 𝓗 ⊆ 𝓗 := Finset.filter_subset ..

lemma smallEdges_subset (r : ℕ) (𝓗 : Finset (Finset α)) : smallEdges r 𝓗 ⊆ 𝓗 :=
  Finset.filter_subset ..

lemma smallEdges_mono {r : ℕ} {𝓗 𝓖 : Finset (Finset α)} (h : 𝓗 ⊆ 𝓖) :
    smallEdges r 𝓗 ⊆ smallEdges r 𝓖 := Finset.filter_subset_filter _ h

lemma unif_bigEdges {s : ℕ} {𝓗 : Finset (Finset α)} (hs : 2 ≤ s) :
    unif s (bigEdges 𝓗) = unif s 𝓗 := by
  ext E
  simp only [mem_unif, mem_bigEdges]
  aesop

lemma unif_smallEdges {r s : ℕ} {𝓗 : Finset (Finset α)} (hs : s < r) :
    unif s (smallEdges r 𝓗) = unif s 𝓗 := by
  ext E
  simp only [mem_unif, mem_smallEdges]
  aesop

variable [DecidableEq α]

/-- The parameters of the container algorithm: a finite vertex set `V`, the uniformity `r` of the
input family, and the probability `p`. -/
structure Params (α : Type*) where
  /-- The finite vertex set. -/
  V : Finset α
  /-- The uniformity of the input family. -/
  r : ℕ
  /-- The probability parameter. -/
  p : ℝ

namespace Params

variable (P : Params α) {𝓗 𝓖 : Finset (Finset α)} {s : ℕ} {L I : Finset α}

/-- The set of vertices of `P.V` that are not loops of `𝓗`. This is the container produced by the
algorithm once it stops. -/
def cont (𝓗 : Finset (Finset α)) : Finset α := {v ∈ P.V | {v} ∉ 𝓗}

variable {P}

@[simp]
lemma mem_cont {v : α} : v ∈ P.cont 𝓗 ↔ v ∈ P.V ∧ {v} ∉ 𝓗 := Finset.mem_filter

lemma cont_subset : P.cont 𝓗 ⊆ P.V := Finset.filter_subset ..

variable (P)

/-- The stopping condition of the algorithm. -/
def Stopped (𝓗 : Finset (Finset α)) : Prop :=
  wt P.p (bigEdges 𝓗) ≤ P.p * (P.cont 𝓗).card

/-- A nonempty set `L ⊆ V` which is not an edge of `𝓗` and whose link inside `𝓗^s` has `p`-weight
at least `1/(4r)`; these are the candidates for the set `Lᵢ` chosen at round `i`. -/
def Good (𝓗 : Finset (Finset α)) (s : ℕ) (L : Finset α) : Prop :=
  L.Nonempty ∧ L ⊆ P.V ∧ L ∉ 𝓗 ∧ 1 / (4 * P.r) ≤ lwt P.p L (unif s 𝓗)

/-- The pair `(s, L)` selected at a round of the algorithm: `s` is the least uniformity admitting a
good set, and `L` is a good set of largest cardinality. -/
def IsPivot (𝓗 : Finset (Finset α)) (s : ℕ) (L : Finset α) : Prop :=
  2 ≤ s ∧ s ≤ P.r ∧ P.Good 𝓗 s L ∧ (∀ s', 2 ≤ s' → s' < s → ∀ L', ¬ P.Good 𝓗 s' L') ∧
    ∀ L', P.Good 𝓗 s L' → L'.card ≤ L.card

/-- The pair `(sᵢ, Lᵢ)` chosen by the algorithm; junk if no such pair exists. -/
noncomputable def pivot (𝓗 : Finset (Finset α)) : ℕ × Finset α :=
  Classical.epsilon fun q ↦ P.IsPivot 𝓗 q.1 q.2

/-! ### Existence of a pivot -/

/-- The structural invariants maintained by the families produced by the algorithm. -/
structure Inv (𝓗 : Finset (Finset α)) : Prop where
  /-- Every edge is a set of vertices. -/
  subset_V : ∀ E ∈ 𝓗, E ⊆ P.V
  /-- No edge is empty. -/
  nonempty : ∀ E ∈ 𝓗, E.Nonempty
  /-- No edge has more than `r` vertices. -/
  card_le : ∀ E ∈ 𝓗, E.card ≤ P.r
  /-- The family is an antichain. -/
  antichain : ∀ E ∈ 𝓗, ∀ F ∈ 𝓗, E ⊆ F → E = F
  /-- Links into uniformities below `r` have small weight. -/
  lwt_le : ∀ s < P.r, ∀ L ⊆ P.V, L.Nonempty → L.card < s → lwt P.p L (unif s 𝓗) ≤ 1 / (2 * P.r)

variable {P}

lemma isPivot_pivot (h : ∃ q : ℕ × Finset α, P.IsPivot 𝓗 q.1 q.2) :
    P.IsPivot 𝓗 (P.pivot 𝓗).1 (P.pivot 𝓗).2 :=
  Classical.epsilon_spec (p := fun q : ℕ × Finset α ↦ P.IsPivot 𝓗 q.1 q.2) h

/-- Every edge with at least two vertices consists of vertices of the container. -/
lemma Inv.subset_cont (hI : P.Inv 𝓗) {E : Finset α} (hE : E ∈ 𝓗) (hcard : 2 ≤ E.card) :
    E ⊆ P.cont 𝓗 := by
  intro v hv
  refine mem_cont.2 ⟨hI.subset_V E hE hv, ?_⟩
  intro hloop
  rw [← hI.antichain _ hloop _ hE (Finset.singleton_subset_iff.2 hv),
    Finset.card_singleton] at hcard
  omega

/-- Double counting the weight of the `s`-uniform part of `𝓗` through the links of its vertices. -/
lemma sum_lwt_singleton (P : Params α) (hs : 1 ≤ s) (h : ∀ E ∈ unif s 𝓗, E ⊆ P.cont 𝓗) :
    P.p * ∑ v ∈ P.cont 𝓗, lwt P.p {v} (unif s 𝓗) = s * wt P.p (unif s 𝓗) := by
  simp only [lwt, Finset.card_singleton, Finset.singleton_subset_iff, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum, wt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (h E hE), Finset.sum_const, nsmul_eq_mul,
    (mem_unif.1 hE).2, ← mul_assoc, mul_comm P.p (s : ℝ), mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hs]

/-- **Existence of a large link** (Lemma 3.1). If the algorithm has not stopped, then some
nonempty non-edge has a link of weight at least `1/(4r)` in some uniformity between `2` and `r`. -/
lemma exists_good (hp : 0 < P.p) (hr : 1 ≤ P.r) (hI : P.Inv 𝓗) (hstop : ¬ P.Stopped 𝓗) :
    ∃ s, 2 ≤ s ∧ s ≤ P.r ∧ ∃ L, P.Good 𝓗 s L := by
  rw [Stopped, not_le] at hstop
  rw [← sum_wt_unif (Finset.Icc 2 P.r) (fun E hE ↦ Finset.mem_Icc.2
    ⟨(mem_bigEdges.1 hE).2, hI.card_le E (mem_bigEdges.1 hE).1⟩)] at hstop
  rw [Finset.sum_congr rfl
    (fun s hs ↦ congrArg (wt P.p) (unif_bigEdges (Finset.mem_Icc.1 hs).1))] at hstop
  have key : ∀ s ∈ Finset.Icc 2 P.r,
      wt P.p (unif s 𝓗) ≤ P.p * ∑ v ∈ P.cont 𝓗, lwt P.p {v} (unif s 𝓗) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hsum : P.p * ∑ v ∈ P.cont 𝓗, lwt P.p {v} (unif s 𝓗) =
        s * wt P.p (unif s 𝓗) := by
      refine sum_lwt_singleton P ?_ ?_
      · omega
      · intro E hE
        apply hI.subset_cont (unif_subset _ _ hE)
        rw [(mem_unif.1 hE).2]
        omega
    nlinarith [wt_nonneg hp.le (unif s 𝓗),
      (Nat.one_le_cast.2 (by omega : 1 ≤ s) : (1 : ℝ) ≤ s), hsum]
  replace key : P.p * (P.cont 𝓗).card <
      P.p * ∑ v ∈ P.cont 𝓗, ∑ s ∈ Finset.Icc 2 P.r, lwt P.p {v} (unif s 𝓗) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact hstop.trans_le (Finset.sum_le_sum key)
  replace key := lt_of_mul_lt_mul_left key hp.le
  obtain ⟨v, hv, hlt⟩ :
      ∃ v ∈ P.cont 𝓗, (1 : ℝ) < ∑ s ∈ Finset.Icc 2 P.r, lwt P.p {v} (unif s 𝓗) :=
    Finset.exists_lt_of_sum_lt (by simpa using key)
  by_contra hcon
  push Not at hcon
  have hbound : ∑ s ∈ Finset.Icc 2 P.r, lwt P.p {v} (unif s 𝓗) ≤
      ((P.r + 1 - 2 : ℕ) : ℝ) * (1 / (4 * P.r)) := by
    rw [← Nat.card_Icc 2 P.r, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s hs
    apply le_of_not_ge
    intro hge
    rw [Finset.mem_Icc] at hs
    exact hcon s hs.1 hs.2 {v} ⟨Finset.singleton_nonempty v,
      Finset.singleton_subset_iff.2 (cont_subset hv), (mem_cont.1 hv).2, hge⟩
  have hquarter : ((P.r + 1 - 2 : ℕ) : ℝ) * (1 / (4 * P.r)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * P.r)]
    have hcast : ((P.r + 1 - 2 : ℕ) : ℝ) ≤ P.r := by
      have : P.r + 1 - 2 ≤ P.r := by omega
      exact_mod_cast this
    linarith [(Nat.one_le_cast.2 hr : (1 : ℝ) ≤ P.r)]
  linarith

/-- **Existence of a pivot.** If the algorithm has not stopped, the pair `(sᵢ, Lᵢ)` of the round
is well defined. -/
lemma exists_isPivot (hp : 0 < P.p) (hr : 1 ≤ P.r) (hI : P.Inv 𝓗) (hstop : ¬ P.Stopped 𝓗) :
    ∃ q : ℕ × Finset α, P.IsPivot 𝓗 q.1 q.2 := by
  classical
  have hex : ∃ s, 2 ≤ s ∧ s ≤ P.r ∧ ∃ L, P.Good 𝓗 s L := exists_good hp hr hI hstop
  obtain ⟨h2, hle, L₀, hL₀⟩ := Nat.find_spec hex
  obtain ⟨L, hLmem, hLmax⟩ := Finset.exists_max_image
    {L ∈ P.V.powerset | P.Good 𝓗 (Nat.find hex) L} Finset.card
    ⟨L₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hL₀.2.1, hL₀⟩⟩
  refine ⟨(Nat.find hex, L), h2, hle, (Finset.mem_filter.1 hLmem).2, ?_, ?_⟩
  · intro s' h2' hlt' L' hL'
    exact Nat.find_min hex hlt' ⟨h2', hlt'.le.trans hle, L', hL'⟩
  · intro L' hL'
    exact hLmax L' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hL'.2.1, hL'⟩)

end Params


/-! ### One round of the algorithm -/

/-- The family `(𝓗 \ ⟨𝓕⟩) ∪ 𝓕` obtained from `𝓗` by discarding the edges that contain an edge
of `𝓕` and adding the edges of `𝓕`. -/
def patch (𝓗 𝓕 : Finset (Finset α)) : Finset (Finset α) :=
  {E ∈ 𝓗 | ¬ ∃ G ∈ 𝓕, G ⊆ E} ∪ 𝓕

lemma mem_patch {𝓗 𝓕 : Finset (Finset α)} {E : Finset α} :
    E ∈ patch 𝓗 𝓕 ↔ (E ∈ 𝓗 ∧ ¬ ∃ G ∈ 𝓕, G ⊆ E) ∨ E ∈ 𝓕 := by
  rw [patch, Finset.mem_union, Finset.mem_filter]

lemma patch_subset_union (𝓗 𝓕 : Finset (Finset α)) : patch 𝓗 𝓕 ⊆ 𝓗 ∪ 𝓕 :=
  Finset.union_subset_union_left (Finset.filter_subset ..)

lemma subset_patch (𝓗 𝓕 : Finset (Finset α)) : 𝓕 ⊆ patch 𝓗 𝓕 := Finset.subset_union_right

/-- The patched family still covers everything that `𝓗` covers. -/
lemma exists_subset_mem_patch {𝓗 𝓕 : Finset (Finset α)} {F : Finset α} (hF : F ∈ 𝓗) :
    ∃ E ∈ patch 𝓗 𝓕, E ⊆ F := by
  by_cases h : ∃ G ∈ 𝓕, G ⊆ F
  · obtain ⟨G, hG, hGF⟩ := h
    exact ⟨G, subset_patch 𝓗 𝓕 hG, hGF⟩
  · exact ⟨F, mem_patch.2 (Or.inl ⟨hF, h⟩), Finset.Subset.refl F⟩

namespace Params

variable {P : Params α} {𝓗 𝓕 : Finset (Finset α)} {s : ℕ} {L : Finset α}

/-- The two families that the algorithm may add at a round: the link of `L` in `𝓗^s`, used when
`L ⊆ I`, and the family `{L}`, used otherwise. -/
def IsNew (𝓗 : Finset (Finset α)) (s : ℕ) (L : Finset α) (𝓕 : Finset (Finset α)) : Prop :=
  𝓕 = link L (unif s 𝓗) ∨ 𝓕 = {L}

lemma Good.exists_superset (hr : 1 ≤ P.r) (hg : P.Good 𝓗 s L) : ∃ E ∈ unif s 𝓗, L ⊆ E := by
  apply exists_of_lwt_pos
  apply lt_of_lt_of_le (div_pos one_pos ?_) hg.2.2.2
  positivity

lemma Good.card_lt (hr : 1 ≤ P.r) (hg : P.Good 𝓗 s L) : L.card < s := by
  obtain ⟨E, hE, hLE⟩ := hg.exists_superset hr
  rw [← (mem_unif.1 hE).2]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨hLE, fun hEq ↦ hg.2.2.1 (hEq ▸ (mem_unif.1 hE).1)⟩

/-- The family added at a round is uniform, of some uniformity between `1` and `s - 1`. -/
lemma IsNew.exists_uniform (hr : 1 ≤ P.r) (hg : P.Good 𝓗 s L) (hnew : IsNew 𝓗 s L 𝓕) :
    ∃ u, 1 ≤ u ∧ u < s ∧ ∀ F ∈ 𝓕, F.card = u := by
  have hLs := hg.card_lt hr
  have hL := Finset.card_pos.2 hg.1
  obtain rfl | rfl := hnew
  · exact ⟨s - L.card, by omega, by omega,
      fun F hF ↦ card_of_mem_link hF fun E hE ↦ (mem_unif.1 hE).2⟩
  · exact ⟨L.card, hL, hLs, by simp⟩

/-- Every set added at a round is a proper subset of an edge of `𝓗`. -/
lemma IsNew.exists_ssubset (hr : 1 ≤ P.r) (hg : P.Good 𝓗 s L) (hnew : IsNew 𝓗 s L 𝓕)
    {F : Finset α} (hF : F ∈ 𝓕) : ∃ G ∈ 𝓗, F ⊂ G := by
  obtain rfl | rfl := hnew
  · obtain ⟨E, hE, hLE, rfl⟩ := exists_superset_of_mem_link hF
    refine ⟨E, (mem_unif.1 hE).1, Finset.ssubset_iff_subset_ne.2
      ⟨Finset.sdiff_subset, ?_⟩⟩
    rintro hEq
    obtain ⟨x, hx⟩ := hg.1
    rw [Finset.sdiff_eq_self_iff_disjoint] at hEq
    exact Finset.disjoint_right.1 hEq hx (hLE hx)
  · rw [Finset.mem_singleton] at hF
    obtain ⟨E, hE, hLE⟩ := hg.exists_superset hr
    subst hF
    exact ⟨E, (mem_unif.1 hE).1, Finset.ssubset_iff_subset_ne.2
      ⟨hLE, fun hEq ↦ hg.2.2.1 (hEq ▸ (mem_unif.1 hE).1)⟩⟩

/-- No edge of `𝓗` is contained in a set added at a round; that is, `𝓕ᵢ ∩ ⟨𝓗ᵢ⟩ = ∅`. -/
lemma IsNew.not_subset (hr : 1 ≤ P.r) (hI : P.Inv 𝓗) (hg : P.Good 𝓗 s L)
    (hnew : IsNew 𝓗 s L 𝓕) {F : Finset α} (hF : F ∈ 𝓕) {E : Finset α} (hE : E ∈ 𝓗) : ¬ E ⊆ F := by
  intro hEF
  obtain ⟨G, hG, hFG⟩ := hnew.exists_ssubset hr hg hF
  apply hFG.2
  rw [← hI.antichain E hE G hG (hEF.trans hFG.le)]
  exact hEF

lemma IsNew.disjoint (hr : 1 ≤ P.r) (hI : P.Inv 𝓗) (hg : P.Good 𝓗 s L) (hnew : IsNew 𝓗 s L 𝓕) :
    Disjoint 𝓕 𝓗 :=
  Finset.disjoint_left.2 fun F hF hF' ↦ hnew.not_subset hr hI hg hF hF' (Finset.Subset.refl F)

lemma IsNew.nonempty (hr : 1 ≤ P.r) (hg : P.Good 𝓗 s L) (hnew : IsNew 𝓗 s L 𝓕) : 𝓕.Nonempty := by
  obtain rfl | rfl := hnew
  · obtain ⟨E, hE, hLE⟩ := hg.exists_superset hr
    exact ⟨E \ L, mem_link.2 ⟨E, hE, hLE, rfl⟩⟩
  · exact Finset.singleton_nonempty L

omit [DecidableEq α] in
/-- A power of `p` with positive exponent is at most `1/(4r)`. -/
lemma pow_le (hp : 0 < P.p) (hp1 : P.p ≤ 1 / (8 * P.r ^ 2)) (hr : 1 ≤ P.r) {k : ℕ} (hk : 1 ≤ k) :
    P.p ^ k ≤ 1 / (4 * P.r) := by
  have hle : P.p ≤ 1 / (4 * P.r) := by
    refine hp1.trans (one_div_le_one_div_of_le ?_ ?_)
    · positivity
    · nlinarith [(Nat.one_le_cast.2 hr : (1 : ℝ) ≤ P.r)]
  refine le_trans ((pow_le_pow_of_le_one hp.le (hp1.trans ?_) hk).trans_eq (pow_one P.p)) hle
  rw [div_le_one (by positivity : (0 : ℝ) < 8 * (P.r : ℝ) ^ 2)]
  nlinarith [(Nat.one_le_cast.2 hr : (1 : ℝ) ≤ P.r)]


/-- **Preservation of the link bound** (Lemma 3.5). -/
lemma IsNew.lwt_patch (hp : 0 < P.p) (hp1 : P.p ≤ 1 / (8 * P.r ^ 2)) (hr : 1 ≤ P.r)
    (hI : P.Inv 𝓗) (hpiv : P.IsPivot 𝓗 s L) (hnew : IsNew 𝓗 s L 𝓕) :
    ∀ s' < P.r, ∀ L' ⊆ P.V, L'.Nonempty → L'.card < s' →
      lwt P.p L' (unif s' (patch 𝓗 𝓕)) ≤ 1 / (2 * P.r) := by
  obtain ⟨-, -, hg, hmin, hmax⟩ := hpiv
  obtain ⟨u, hu1, hus, hu⟩ := hnew.exists_uniform hr hg
  obtain ⟨F₀, hF₀⟩ := hnew.nonempty hr hg
  intro s' hs' L' hL'V hL'ne hL'card
  refine (lwt_mono hp.le
    (?_ : unif s' (patch 𝓗 𝓕) ⊆ unif s' 𝓗 ∪ unif s' 𝓕)).trans
      ((lwt_union_le hp.le L' (unif s' 𝓗) (unif s' 𝓕)).trans ?_)
  · rw [unif, unif, unif, ← Finset.filter_union]
    exact Finset.filter_subset_filter _ (patch_subset_union 𝓗 𝓕)
  · by_cases hne : s' = u
    · rw [hne] at hL'card ⊢
      have h1 : lwt P.p L' (unif u 𝓗) ≤ 1 / (4 * P.r) := by
        by_cases hL'H : L' ∈ 𝓗
        · rw [lwt_eq_zero]
          · positivity
          · intro E hE hsubE
            rw [hI.antichain L' hL'H E (mem_unif.1 hE).1 hsubE, (mem_unif.1 hE).2] at hL'card
            exact hL'card.false
        · exact le_of_not_gt fun hgt ↦ hmin u
            ((Nat.succ_le_succ (Finset.card_pos.2 hL'ne)).trans
              (Nat.succ_le_iff.2 hL'card)) hus L' ⟨hL'ne, hL'V, hL'H, hgt.le⟩
      have h2 : lwt P.p L' (unif u 𝓕) ≤ 1 / (4 * P.r) := by
        rw [unif_eq_self hu]
        obtain rfl | rfl := hnew
        · by_cases hd : Disjoint L' L
          · rw [lwt_link_of_disjoint hd]
            have hcardlt : (L' ∪ L).card < s := by
              rw [Finset.card_union_of_disjoint hd]
              rw [← hu F₀ hF₀, card_of_mem_link hF₀
                fun E hE ↦ (mem_unif.1 hE).2] at hL'card
              omega
            by_cases hmem : L' ∪ L ∈ 𝓗
            · rw [lwt_eq_zero]
              · positivity
              · intro E hE hsubE
                rw [hI.antichain _ hmem E (mem_unif.1 hE).1 hsubE, (mem_unif.1 hE).2] at hcardlt
                exact hcardlt.false
            · apply le_of_not_gt
              intro hgt
              have hle := hmax (L' ∪ L) ⟨Finset.Nonempty.mono Finset.subset_union_left hL'ne,
                Finset.union_subset hL'V hg.2.1, hmem, hgt.le⟩
              rw [Finset.card_union_of_disjoint hd] at hle
              exact (not_lt_of_ge hle) (lt_add_of_pos_left L.card (Finset.card_pos.2 hL'ne))
          · rw [lwt_link_of_not_disjoint hd]
            positivity
        · rw [lwt_singleton]
          split
          · apply pow_le hp hp1 hr
            rw [hu L (Finset.mem_singleton_self L)]
            omega
          · positivity
      convert add_le_add h1 h2 using 1
      ring
    · have hempty : unif s' 𝓕 = ∅ := by
        apply unif_eq_empty
        intro G hG
        rw [hu G hG]
        intro h
        exact hne h.symm
      rw [hempty, lwt_empty, add_zero]
      exact hI.lwt_le s' hs' L' hL'V hL'ne hL'card

/-- **Preservation of the invariants** by a round of the algorithm. -/
lemma IsNew.inv_patch (hp : 0 < P.p) (hp1 : P.p ≤ 1 / (8 * P.r ^ 2)) (hr : 1 ≤ P.r)
    (hI : P.Inv 𝓗) (hpiv : P.IsPivot 𝓗 s L) (hnew : IsNew 𝓗 s L 𝓕) : P.Inv (patch 𝓗 𝓕) := by
  have hg := hpiv.2.2.1
  obtain ⟨u, hu1, hus, hu⟩ := hnew.exists_uniform hr hg
  refine ⟨?_, ?_, ?_, ?_, hnew.lwt_patch hp hp1 hr hI hpiv⟩
  · intro E hE
    rcases mem_patch.1 hE with ⟨hE, -⟩ | hE
    · exact hI.subset_V E hE
    · obtain ⟨G, hG, hEG⟩ := hnew.exists_ssubset hr hpiv.2.2.1 hE
      exact hEG.le.trans (hI.subset_V G hG)
  · intro E hE
    rcases mem_patch.1 hE with ⟨hE, -⟩ | hE
    · exact hI.nonempty E hE
    · rw [← Finset.card_pos, hu E hE]
      omega
  · intro E hE
    rcases mem_patch.1 hE with ⟨hE, -⟩ | hE
    · exact hI.card_le E hE
    · rw [hu E hE]
      exact hus.le.trans hpiv.2.1
  · intro E hE F hF hEF
    rcases mem_patch.1 hE with ⟨hE1, hE2⟩ | hE1
    · rcases mem_patch.1 hF with ⟨hF1, -⟩ | hF1
      · exact hI.antichain E hE1 F hF1 hEF
      · exact absurd hEF (hnew.not_subset hr hI hg hF1 hE1)
    · rcases mem_patch.1 hF with ⟨-, hF2⟩ | hF1
      · exact absurd ⟨E, hE1, hEF⟩ hF2
      · apply Finset.eq_of_subset_of_card_le hEF
        rw [hu E hE1, hu F hF1]


/-- **Corollary 3.6.** The link of a nonempty set containing no edge of `𝓗` has weight at most
`1/2` inside the edges of `𝓗` with fewer than `r` vertices. -/
lemma Inv.lwt_smallEdges_le (hr : 1 ≤ P.r) (hI : P.Inv 𝓗) {G : Finset α}
    (hGne : G.Nonempty) (hGV : G ⊆ P.V) (hG : ∀ E ∈ 𝓗, ¬ E ⊆ G) :
    lwt P.p G (smallEdges P.r 𝓗) ≤ 1 / 2 := by
  have hterm : ∀ s' ∈ Finset.range P.r,
      lwt P.p G (unif s' (smallEdges P.r 𝓗)) ≤ 1 / (2 * (P.r : ℝ)) := by
    intro s' hs'
    rw [Finset.mem_range] at hs'
    rw [unif_smallEdges hs']
    rcases lt_or_ge G.card s' with hlt | hge
    · exact hI.lwt_le s' hs' G hGV hGne hlt
    · rw [lwt_eq_zero]
      · positivity
      · intro E hE hGE
        apply hG E (mem_unif.1 hE).1
        apply (Finset.eq_of_subset_of_card_le hGE ?_).ge
        rw [(mem_unif.1 hE).2]
        exact hge
  rw [← sum_lwt_unif (Finset.range P.r) fun E hE ↦ Finset.mem_range.2 (mem_smallEdges.1 hE).2]
  apply (Finset.sum_le_sum hterm).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hr0 : (P.r : ℝ) ≠ 0 := by positivity
  field_simp [hr0]
  norm_num

/-- **The weight of the small edges grows** (Lemma 3.7). -/
lemma IsNew.wt_smallEdges (hp : 0 < P.p) (hr : 1 ≤ P.r) (hI : P.Inv 𝓗)
    (hpiv : P.IsPivot 𝓗 s L) (hnew : IsNew 𝓗 s L 𝓕) :
    wt P.p (smallEdges P.r 𝓗) + wt P.p 𝓕 / 2 ≤ wt P.p (smallEdges P.r (patch 𝓗 𝓕)) := by
  obtain ⟨-, hsr, hg, -, -⟩ := hpiv
  obtain ⟨u, hu1, hus, hu⟩ := hnew.exists_uniform hr hg
  have hFsmall : smallEdges P.r 𝓕 = 𝓕 := by
    apply Finset.filter_true_of_mem
    intro F hF
    rw [hu F hF]
    omega
  have hsplit : smallEdges P.r (patch 𝓗 𝓕)
      = smallEdges P.r {E ∈ 𝓗 | ¬ ∃ G ∈ 𝓕, G ⊆ E} ∪ 𝓕 := by
    rw [patch, smallEdges, Finset.filter_union, ← smallEdges, ← smallEdges, hFsmall]
  have hcover : smallEdges P.r 𝓗 ⊆ smallEdges P.r {E ∈ 𝓗 | ¬ ∃ G ∈ 𝓕, G ⊆ E}
      ∪ {E ∈ smallEdges P.r 𝓗 | ∃ G ∈ 𝓕, G ⊆ E} := by
    intro E hE
    by_cases h : ∃ G ∈ 𝓕, G ⊆ E
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hE, h⟩)
    · exact Finset.mem_union_left _ (mem_smallEdges.2
        ⟨Finset.mem_filter.2 ⟨(mem_smallEdges.1 hE).1, h⟩, (mem_smallEdges.1 hE).2⟩)
  have hdisj : Disjoint (smallEdges P.r {E ∈ 𝓗 | ¬ ∃ G ∈ 𝓕, G ⊆ E}) 𝓕 :=
    Finset.disjoint_of_subset_left
      ((smallEdges_subset _ _).trans (Finset.filter_subset ..)) (hnew.disjoint hr hI hg).symm
  have hwtB : wt P.p {E ∈ smallEdges P.r 𝓗 | ∃ G ∈ 𝓕, G ⊆ E} ≤ wt P.p 𝓕 / 2 := by
    refine (wt_mono hp.le ?_).trans ((wt_biUnion_le hp.le 𝓕
      fun G ↦ {E ∈ smallEdges P.r 𝓗 | G ⊆ E}).trans ?_)
    · intro E hE
      obtain ⟨hE1, G, hG, hGE⟩ := Finset.mem_filter.1 hE
      exact Finset.mem_biUnion.2 ⟨G, hG, Finset.mem_filter.2 ⟨hE1, hGE⟩⟩
    · rw [wt, Finset.sum_div]
      apply Finset.sum_le_sum
      intro G hG
      rw [wt_filter_superset]
      obtain ⟨K, hK, hGK⟩ := hnew.exists_ssubset hr hg hG
      have hGne : G.Nonempty := by
        rw [← Finset.card_pos, hu G hG]
        omega
      have hlink : lwt P.p G (smallEdges P.r 𝓗) ≤ 1 / 2 :=
        hI.lwt_smallEdges_le hr hGne (hGK.le.trans (hI.subset_V K hK))
          fun E hE ↦ hnew.not_subset hr hI hg hG hE
      nlinarith [hlink, pow_nonneg hp.le G.card,
        lwt_nonneg hp.le G (smallEdges P.r 𝓗)]
  have hle := (wt_mono hp.le hcover).trans (wt_union_le hp.le _ _)
  rw [hsplit, wt_union_of_disjoint hdisj]
  linarith


/-- **The up-set generated by the current family grows strictly** (Lemma 3.3). -/
lemma IsNew.upset_ssubset (hr : 1 ≤ P.r) (hI : P.Inv 𝓗) (hpiv : P.IsPivot 𝓗 s L)
    (hnew : IsNew 𝓗 s L 𝓕) : upset P.V 𝓗 ⊂ upset P.V (patch 𝓗 𝓕) := by
  obtain ⟨F₀, hF₀⟩ := hnew.nonempty hr hpiv.2.2.1
  obtain ⟨K, hK, hFK⟩ := hnew.exists_ssubset hr hpiv.2.2.1 hF₀
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨F₀, ?_, ?_⟩
  · intro F hF
    obtain ⟨hFV, E, hE, hEF⟩ := mem_upset.1 hF
    obtain ⟨E', hE', hE'E⟩ := exists_subset_mem_patch (𝓕 := 𝓕) hE
    exact mem_upset.2 ⟨hFV, E', hE', hE'E.trans hEF⟩
  · exact mem_upset.2 ⟨hFK.le.trans (hI.subset_V K hK), F₀, subset_patch 𝓗 𝓕 hF₀,
      Finset.Subset.refl F₀⟩
  · intro hmem
    obtain ⟨-, E, hE, hEF⟩ := mem_upset.1 hmem
    exact hnew.not_subset hr hI hpiv.2.2.1 hF₀ hE hEF


/-! ### The algorithm -/

variable (P)

noncomputable instance decidableStopped (𝓗 : Finset (Finset α)) : Decidable (P.Stopped 𝓗) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The family `𝓕ᵢ` added at a round of the algorithm on input `I`: the link of `Lᵢ` in `𝓗ᵢ^{sᵢ}`
if `Lᵢ ⊆ I`, and `{Lᵢ}` otherwise. -/
noncomputable def newEdges (I : Finset α) (𝓗 : Finset (Finset α)) : Finset (Finset α) :=
  if (P.pivot 𝓗).2 ⊆ I then link (P.pivot 𝓗).2 (unif (P.pivot 𝓗).1 𝓗) else {(P.pivot 𝓗).2}

/-- One round of the algorithm on input `I`; the state is a pair `(𝓗ᵢ, Sᵢ)`. Once the stopping
condition holds the state no longer changes. -/
noncomputable def step (I : Finset α) (st : Finset (Finset α) × Finset α) :
    Finset (Finset α) × Finset α :=
  if P.Stopped st.1 then st
  else (patch st.1 (P.newEdges I st.1),
    if (P.pivot st.1).2 ⊆ I then st.2 ∪ (P.pivot st.1).2 else st.2)

/-- The state of the algorithm after `i` rounds on input `I`. -/
noncomputable def run (I : Finset α) (𝓗₀ : Finset (Finset α)) (i : ℕ) :
    Finset (Finset α) × Finset α := (P.step I)^[i] (𝓗₀, ∅)

/-- The state after a positive answer: the pivot joins the fingerprint and the edges through it
are replaced by its link. -/
noncomputable def yes (st : Finset (Finset α) × Finset α) : Finset (Finset α) × Finset α :=
  (patch st.1 (link (P.pivot st.1).2 (unif (P.pivot st.1).1 st.1)), st.2 ∪ (P.pivot st.1).2)

/-- The state after a negative answer: the pivot itself becomes an edge. -/
noncomputable def no (st : Finset (Finset α) × Finset α) : Finset (Finset α) × Finset α :=
  (patch st.1 {(P.pivot st.1).2}, st.2)

/-- The algorithm as an interrogation: it probes the pivot `Lᵢ` and branches on whether it is
contained in the input. -/
noncomputable def interrogation : Interrogation (Finset (Finset α) × Finset α) α where
  probe st := (P.pivot st.1).2
  Stop st := P.Stopped st.1
  yes := P.yes
  no := P.no
  ans := Prod.snd
  probe_subset _ := Finset.subset_union_right
  ans_mono_yes _ := Finset.subset_union_left
  ans_mono_no _ := Finset.Subset.refl _

variable {P}

@[simp]
lemma run_zero (I : Finset α) (𝓗₀ : Finset (Finset α)) : P.run I 𝓗₀ 0 = (𝓗₀, ∅) := rfl

@[simp]
lemma run_succ (I : Finset α) (𝓗₀ : Finset (Finset α)) (i : ℕ) :
    P.run I 𝓗₀ (i + 1) = P.step I (P.run I 𝓗₀ i) :=
  Function.iterate_succ_apply' _ _ _

lemma isNew_newEdges (P : Params α) (I : Finset α) (𝓗 : Finset (Finset α)) :
    IsNew 𝓗 (P.pivot 𝓗).1 (P.pivot 𝓗).2 (P.newEdges I 𝓗) := by
  rw [newEdges]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma step_of_stopped {st : Finset (Finset α) × Finset α} (I : Finset α) (h : P.Stopped st.1) :
    P.step I st = st := by rw [step, if_pos h]

/-- One round of the algorithm is one step of its interrogation. -/
lemma step_eq (I : Finset α) (st : Finset (Finset α) × Finset α) :
    P.step I st = P.interrogation.step I st := by
  by_cases hs : P.Stopped st.1
  · rw [step_of_stopped I hs, Interrogation.step_of_stop (Q := P.interrogation) hs]
  · by_cases hL : (P.pivot st.1).2 ⊆ I
    · rw [Interrogation.step_of_yes (Q := P.interrogation) hs hL, step, if_neg hs, newEdges,
        if_pos hL, if_pos hL]
      rfl
    · rw [Interrogation.step_of_no (Q := P.interrogation) hs hL, step, if_neg hs, newEdges,
        if_neg hL, if_neg hL]
      rfl

/-- The run of the algorithm is the run of its interrogation. -/
lemma run_eq (I : Finset α) (𝓗₀ : Finset (Finset α)) (i : ℕ) :
    P.run I 𝓗₀ i = P.interrogation.run I i (𝓗₀, ∅) := by
  have h : P.step I = P.interrogation.step I := funext fun st => step_eq I st
  rw [run, Interrogation.run, h]

/-- The invariants maintained by the state of the algorithm. -/
structure RunInv (P : Params α) (𝓗₀ : Finset (Finset α)) (I : Finset α)
    (st : Finset (Finset α) × Finset α) : Prop where
  /-- The current family satisfies the structural invariants. -/
  inv : P.Inv st.1
  /-- The current family covers the input family. -/
  covers : ∀ F ∈ 𝓗₀, ∃ E ∈ st.1, E ⊆ F
  /-- The input set is independent in the current family. -/
  indep : ∀ E ∈ st.1, ¬ E ⊆ I
  /-- The fingerprint is contained in the input set. -/
  fing_subset : st.2 ⊆ I
  /-- The fingerprint is controlled by the weight of the small edges. -/
  fing_card : (st.2.card : ℝ) ≤ 8 * P.r ^ 2 * wt P.p (smallEdges P.r st.1)

/-- The independent input is contained in the current container. -/
lemma RunInv.indep_subset_cont {𝓗₀ : Finset (Finset α)} {I : Finset α}
    {st : Finset (Finset α) × Finset α} (h : P.RunInv 𝓗₀ I st) (hIV : I ⊆ P.V) :
    I ⊆ P.cont st.1 := by
  intro v hv
  apply mem_cont.2
  constructor
  · exact hIV hv
  · intro hloop
    exact h.indep _ hloop (Finset.singleton_subset_iff.2 hv)

/-- A covered edge contained in the current container is covered by a current edge of size at
least two. -/
lemma RunInv.exists_mem_bigEdges {𝓗₀ : Finset (Finset α)} {I : Finset α}
    {st : Finset (Finset α) × Finset α} (h : P.RunInv 𝓗₀ I st) {F : Finset α}
    (hF : F ∈ 𝓗₀) (hFC : F ⊆ P.cont st.1) : ∃ E ∈ bigEdges st.1, E ⊆ F := by
  obtain ⟨E, hE, hEF⟩ := h.covers F hF
  refine ⟨E, mem_bigEdges.2 ⟨hE, ?_⟩, hEF⟩
  by_contra hcard
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
    (le_antisymm (by omega) (Finset.card_pos.2 (h.inv.nonempty E hE)))
  exact (mem_cont.1 (hFC (hEF (Finset.mem_singleton_self v)))).2 hE


section run

variable {𝓗₀ : Finset (Finset α)} {I : Finset α} {st : Finset (Finset α) × Finset α}

/-- **The invariants are preserved by a round of the algorithm.** -/
lemma RunInv.step (hp : 0 < P.p) (hp1 : P.p ≤ 1 / (8 * P.r ^ 2)) (hr : 1 ≤ P.r)
    (h : P.RunInv 𝓗₀ I st) : P.RunInv 𝓗₀ I (P.step I st) := by
  by_cases hstop : P.Stopped st.1
  · rwa [step_of_stopped I hstop]
  rw [Params.step, if_neg hstop]
  have hpiv := isPivot_pivot (exists_isPivot hp hr h.inv hstop)
  have hnew := isNew_newEdges P I st.1
  have hpos : (0 : ℝ) ≤ 8 * (P.r : ℝ) ^ 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_left (hnew.wt_smallEdges hp hr h.inv hpiv) hpos
  rw [mul_add] at hstep
  refine ⟨hnew.inv_patch hp hp1 hr h.inv hpiv, ?_, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨E, hE, hEF⟩ := h.covers F hF
    obtain ⟨E', hE', hE'E⟩ := exists_subset_mem_patch (𝓕 := P.newEdges I st.1) hE
    exact ⟨E', hE', hE'E.trans hEF⟩
  · intro E hE
    rcases mem_patch.1 hE with ⟨hE, -⟩ | hE
    · exact h.indep E hE
    · rw [newEdges] at hE
      split at hE
      · rename_i hLI
        obtain ⟨F, hF, hLF, rfl⟩ := exists_superset_of_mem_link hE
        intro hsub
        apply h.indep F (unif_subset _ _ hF)
        intro x hx
        by_cases hxL : x ∈ (P.pivot st.1).2
        · exact hLI hxL
        · exact hsub (Finset.mem_sdiff.2 ⟨hx, hxL⟩)
      · rename_i hLI
        rw [Finset.mem_singleton] at hE
        subst hE
        exact hLI
  · split
    · rename_i hLI
      exact Finset.union_subset h.fing_subset hLI
    · exact h.fing_subset
  · by_cases hLI : (P.pivot st.1).2 ⊆ I
    · rw [if_pos hLI]
      have hwtF : 1 / (4 * (P.r : ℝ)) ≤ wt P.p (P.newEdges I st.1) := by
        rw [newEdges, if_pos hLI, wt_link]
        exact hpiv.2.2.1.2.2.2
      have hcardU : ((st.2 ∪ (P.pivot st.1).2).card : ℝ) ≤ st.2.card + P.r := by
        exact_mod_cast (Finset.card_union_le st.2 (P.pivot st.1).2).trans
          (Nat.add_le_add_left ((hpiv.2.2.1.card_lt hr).le.trans hpiv.2.1) _)
      have hmul : (P.r : ℝ)
          ≤ 8 * (P.r : ℝ) ^ 2 * (wt P.p (P.newEdges I st.1) / 2) := by
        convert mul_le_mul_of_nonneg_left (by linarith :
          1 / (4 * (P.r : ℝ)) / 2 ≤ wt P.p (P.newEdges I st.1) / 2) hpos using 1
        · rfl
        · have hr0 : (P.r : ℝ) ≠ 0 := by positivity
          field_simp [hr0]
          ring
      linarith [h.fing_card]
    · rw [if_neg hLI]
      nlinarith [h.fing_card, wt_nonneg hp.le (P.newEdges I st.1)]


/-- The initial state satisfies the invariants. -/
lemma runInv_init (hr : 1 ≤ P.r) (hsub : ∀ E ∈ 𝓗₀, E ⊆ P.V) (hunif : ∀ E ∈ 𝓗₀, E.card = P.r)
    (hind : ∀ E ∈ 𝓗₀, ¬ E ⊆ I) : P.RunInv 𝓗₀ I (𝓗₀, ∅) := by
  have hsmall : smallEdges P.r 𝓗₀ = ∅ := by
    apply Finset.filter_false_of_mem
    intro E hE
    rw [hunif E hE]
    omega
  refine ⟨⟨hsub, ?_, ?_, ?_, ?_⟩, ?_, hind, Finset.empty_subset I, ?_⟩
  · intro E hE
    rw [← Finset.card_pos, hunif E hE]
    omega
  · intro E hE
    rw [hunif E hE]
  · intro E hE F hF hEF
    apply Finset.eq_of_subset_of_card_le hEF
    rw [hunif E hE, hunif F hF]
  · intro s hs L hLV hLne hL
    have hempty : unif s 𝓗₀ = ∅ := by
      apply unif_eq_empty
      intro E hE
      rw [hunif E hE]
      omega
    rw [hempty, lwt_empty]
    positivity
  · intro F hF
    exact ⟨F, hF, Finset.Subset.refl F⟩
  · rw [hsmall]
    simp

/-- The invariants hold after every round. -/
lemma runInv_run (hp : 0 < P.p) (hp1 : P.p ≤ 1 / (8 * P.r ^ 2)) (hr : 1 ≤ P.r)
    (hbase : P.RunInv 𝓗₀ I (𝓗₀, ∅)) (i : ℕ) : P.RunInv 𝓗₀ I (P.run I 𝓗₀ i) := by
  induction i with
  | zero => exact hbase
  | succ i ih => rw [run_succ]; exact ih.step hp hp1 hr

/-- Once the stopping condition holds the state no longer changes. -/
lemma run_eq_of_stopped {i : ℕ} (h : P.Stopped (P.run I 𝓗₀ i).1) :
    ∀ {j}, i ≤ j → P.run I 𝓗₀ j = P.run I 𝓗₀ i := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [Nat.le_zero.1 hj]
  | succ j ih =>
    intro hj
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · rw [run_succ, ih (by omega), step_of_stopped I h]
    · rw [Nat.le_antisymm hge hj]

/-- The fingerprint only grows. -/
lemma fing_mono (I : Finset α) (𝓗₀ : Finset (Finset α)) {i j : ℕ} (hij : i ≤ j) :
    (P.run I 𝓗₀ i).2 ⊆ (P.run I 𝓗₀ j).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h : P.run I 𝓗₀ (i + k) = P.interrogation.run I k (P.run I 𝓗₀ i) := by
    rw [run_eq, run_eq, Interrogation.run, Interrogation.run, add_comm i k,
      Function.iterate_add_apply, Interrogation.run]
  rw [h]
  exact Interrogation.ans_mono_run P.interrogation I k _

/-- **Termination** (Lemma 3.2): after `2 ^ |V| + 1` rounds the algorithm has stopped. -/
lemma stopped_run (hp : 0 < P.p) (hp1 : P.p ≤ 1 / (8 * P.r ^ 2)) (hr : 1 ≤ P.r)
    (hbase : P.RunInv 𝓗₀ I (𝓗₀, ∅)) :
    P.Stopped (P.run I 𝓗₀ (P.V.powerset.card + 1)).1 := by
  by_contra hcon
  have hnot : ∀ j ≤ P.V.powerset.card + 1, ¬ P.Stopped (P.run I 𝓗₀ j).1 := by
    intro j hj hstop
    rw [run_eq_of_stopped hstop hj] at hcon
    exact hcon hstop
  have hgrow : ∀ i ≤ P.V.powerset.card + 1, i ≤ (upset P.V (P.run I 𝓗₀ i).1).card := by
    intro i
    induction i with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ i ih =>
      intro hi
      apply Nat.succ_le_of_lt
      apply lt_of_le_of_lt (ih (by omega))
      rw [run_succ, Params.step, if_neg (hnot i (by omega))]
      exact Finset.card_lt_card ((isNew_newEdges P I _).upset_ssubset hr
        (runInv_run hp hp1 hr hbase i).inv
        (isPivot_pivot (exists_isPivot hp hr (runInv_run hp hp1 hr hbase i).inv
          (hnot i (by omega)))))
  have hbig := hgrow _ le_rfl
  have hle : (upset P.V (P.run I 𝓗₀ (P.V.powerset.card + 1)).1).card ≤ P.V.powerset.card :=
    Finset.card_le_card upset_subset_powerset
  omega

/-- **The container depends on the input only through the fingerprint** (Lemma 3.9). -/
lemma run_congr (hp : 0 < P.p) (hp1 : P.p ≤ 1 / (8 * P.r ^ 2)) (hr : 1 ≤ P.r) {I' : Finset α}
    (hbase : P.RunInv 𝓗₀ I (𝓗₀, ∅)) (hbase' : P.RunInv 𝓗₀ I' (𝓗₀, ∅))
    (hS : (P.run I 𝓗₀ (P.V.powerset.card + 1)).2 = (P.run I' 𝓗₀ (P.V.powerset.card + 1)).2)
    (i : ℕ) : P.run I 𝓗₀ i = P.run I' 𝓗₀ i := by
  have key : ∀ J : Finset α, P.RunInv 𝓗₀ J (𝓗₀, ∅) → ∀ k,
      (P.run J 𝓗₀ k).2 ⊆ (P.run J 𝓗₀ (P.V.powerset.card + 1)).2 := by
    intro J hJ k
    rcases le_or_gt k (P.V.powerset.card + 1) with hk | hk
    · exact fing_mono J 𝓗₀ hk
    · rw [run_eq_of_stopped (stopped_run hp hp1 hr hJ) hk.le]
  have hAI : (P.run I 𝓗₀ (P.V.powerset.card + 1)).2 ⊆ I :=
    (runInv_run hp hp1 hr hbase _).fing_subset
  have hAI' : (P.run I 𝓗₀ (P.V.powerset.card + 1)).2 ⊆ I' :=
    hS.subset.trans (runInv_run hp hp1 hr hbase' _).fing_subset
  rw [run_eq, run_eq]
  exact Interrogation.run_congr (Q := P.interrogation) hAI hAI' i (𝓗₀, ∅)
    (by rw [← run_eq]; exact key I hbase i)
    (by rw [← run_eq]; exact (key I' hbase' i).trans hS.symm.subset)

end run


/-- Once the algorithm has stopped, the current family has `p`-weight at most `p|V|`. -/
lemma Stopped.wt_le (hI : P.Inv 𝓗) (hstop : P.Stopped 𝓗) : wt P.p 𝓗 ≤ P.p * P.V.card := by
  have hbig : wt P.p (bigEdges 𝓗) ≤ P.p * (P.cont 𝓗).card := hstop
  have hdisj : Disjoint (unif 1 𝓗) (bigEdges 𝓗) := by
    apply Finset.disjoint_left.2
    intro E hE hE'
    rw [mem_unif] at hE
    rw [mem_bigEdges] at hE'
    omega
  have hone : unif 1 𝓗 = (P.V \ P.cont 𝓗).image (fun v ↦ ({v} : Finset α)) := by
    ext E
    simp only [mem_unif, Finset.mem_image, Finset.mem_sdiff, mem_cont, not_and, not_not]
    constructor
    · rintro ⟨hE, hcard⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
      exact ⟨v, ⟨hI.subset_V _ hE (Finset.mem_singleton_self v), fun _ ↦ hE⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hmem⟩, rfl⟩
      exact ⟨hmem hv, Finset.card_singleton v⟩
  have hsplit : wt P.p 𝓗 = wt P.p (unif 1 𝓗) + wt P.p (bigEdges 𝓗) := by
    rw [← wt_union_of_disjoint hdisj]
    congr 1
    ext E
    simp only [Finset.mem_union, mem_unif, mem_bigEdges]
    constructor
    · intro hE
      rcases Nat.lt_or_ge E.card 2 with hlt | hge
      · exact Or.inl ⟨hE, le_antisymm (by omega) (Finset.card_pos.2 (hI.nonempty E hE))⟩
      · exact Or.inr ⟨hE, hge⟩
    · rintro (⟨hE, -⟩ | ⟨hE, -⟩) <;> exact hE
  have hwt1 : wt P.p (unif 1 𝓗) = ((P.V.card : ℝ) - (P.cont 𝓗).card) * P.p := by
    rw [hone, wt, Finset.sum_image fun x _ y _ hxy ↦ Finset.singleton_injective hxy]
    simp only [Finset.card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_sdiff_of_subset cont_subset,
      Nat.cast_sub (Finset.card_le_card (cont_subset (P := P) (𝓗 := 𝓗)))]
  rw [hsplit, hwt1]
  linarith

/-- At a stopped state, the fingerprint has the required final cardinality bound. -/
lemma RunInv.fing_card_le {𝓗₀ : Finset (Finset α)} {I : Finset α}
    {st : Finset (Finset α) × Finset α} (h : P.RunInv 𝓗₀ I st) (hp : 0 < P.p)
    (hstop : P.Stopped st.1) :
    (st.2.card : ℝ) ≤ 8 * P.r ^ 2 * P.p * P.V.card := by
  nlinarith [h.fing_card, sq_nonneg (P.r : ℝ),
    wt_mono hp.le (smallEdges_subset P.r st.1),
    hstop.wt_le h.inv]

end Params

/-! ### The container lemma for finite set families -/

open Params in
omit [DecidableEq α] in
/-- **The cover container lemma**, in the language of finite families of finite sets: for an
`r`-uniform family `𝓗₀` on a finite vertex set `V` and `p ∈ (0, 1/(8r²)]`, the sets containing no
member of `𝓗₀` admit a container family whose fingerprints have at most `8r²p|V|` elements and
whose containers have a small `p`-cover. -/
theorem exists_containers_finset {V : Finset α} {𝓗₀ : Finset (Finset α)} {r : ℕ} {p : ℝ}
    (hsub : ∀ E ∈ 𝓗₀, E ⊆ V) (hunif : ∀ E ∈ 𝓗₀, E.card = r)
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ 𝒞 : ContainerFamily (indepFinsets V 𝓗₀),
      𝒞.FingerprintsSatisfy (fun S ↦ S ⊆ V ∧ (S.card : ℝ) ≤ 8 * r ^ 2 * p * V.card) ∧
      𝒞.ContainersSatisfy (fun C ↦ C ⊆ V ∧ HasSmallCover p 𝓗₀ C) := by
  classical
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · norm_num at hp
      linarith
    · exact h
  obtain ⟨P, rfl, rfl, rfl⟩ : ∃ P : Params α, P.V = V ∧ P.r = r ∧ P.p = p :=
    ⟨⟨V, r, p⟩, rfl, rfl, rfl⟩
  set 𝓘 : Set (Finset α) := indepFinsets P.V 𝓗₀ with h𝓘
  set N := P.V.powerset.card + 1 with hN
  set g : Finset α → Finset α := fun I ↦ (P.run I 𝓗₀ N).2 with hg
  set f : Finset α → Finset α :=
    fun S ↦ if h : ∃ I ∈ 𝓘, g I = S then P.cont (P.run h.choose 𝓗₀ N).1 else ∅ with hf
  have hfval : ∀ (S : Finset α) (h : ∃ I ∈ 𝓘, g I = S),
      f S = P.cont (P.run h.choose 𝓗₀ N).1 := fun _ h ↦ dif_pos h
  have hbase : ∀ I ∈ 𝓘, P.RunInv 𝓗₀ I (𝓗₀, ∅) := fun I hI ↦
    Params.runInv_init hr hsub hunif hI.2
  refine ⟨{ fingerprints := g '' 𝓘
            fingerprint := g
            fingerprint_mem := fun I hI ↦ Set.mem_image_of_mem g hI
            fingerprint_le := fun I hI ↦
              (Params.runInv_run hp₀ hp hr (hbase I hI) N).fing_subset
            container := f
            le_container := ?_ }, ?_, ?_⟩
  · intro I hI
    have hex : ∃ I' ∈ 𝓘, g I' = g I := ⟨I, hI, rfl⟩
    change I ⊆ f (g I)
    rw [hfval _ hex, ← Params.run_congr hp₀ hp hr (hbase I hI)
      (hbase _ hex.choose_spec.1) hex.choose_spec.2.symm N]
    exact (Params.runInv_run hp₀ hp hr (hbase I hI) N).indep_subset_cont hI.1
  · rintro _ ⟨I, hI, rfl⟩
    have hrun := Params.runInv_run hp₀ hp hr (hbase I hI) N
    exact ⟨hrun.fing_subset.trans hI.1,
      hrun.fing_card_le hp₀ (Params.stopped_run hp₀ hp hr (hbase I hI))⟩
  · refine ContainerFamily.ContainersSatisfy.of_forall_fingerprints ?_
    rintro _ ⟨I, hI, rfl⟩
    have hex : ∃ I' ∈ 𝓘, g I' = g I := ⟨I, hI, rfl⟩
    have hrun := Params.runInv_run hp₀ hp hr (hbase _ hex.choose_spec.1) N
    have hstop := Params.stopped_run hp₀ hp hr (hbase _ hex.choose_spec.1)
    change f (g I) ⊆ P.V ∧ HasSmallCover P.p 𝓗₀ (f (g I))
    rw [hfval _ hex]
    refine ⟨Params.cont_subset, bigEdges (P.run hex.choose 𝓗₀ N).1, ?_, ?_, ?_, ?_⟩
    · exact fun E hE ↦ hrun.inv.subset_cont (mem_bigEdges.1 hE).1 (mem_bigEdges.1 hE).2
    · exact fun E hE ↦ (mem_bigEdges.1 hE).2
    · exact fun F hF hFC ↦ hrun.exists_mem_bigEdges hF hFC
    · exact hstop

end HypergraphContainers
