/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Basic
import HypergraphContainers.Interrogation

/-!
# One round of the ordered cover descent

A *round* lowers one coordinate of the profile.  Starting from a family `G0` of edges of the
original hypergraph, all of whose remainders `E \ P` have profile at most `addC c xnew`, it
repeatedly queries the current maximum-degree vertex `u` of the class `cls c`:

* if `u ∈ I`, the vertex is recorded in the fingerprint `S` and every active edge through `u` is
  *linked*, i.e. moved to the output family `G`;
* if `u ∉ I`, the vertex is recorded in `W` and every active edge through `u` is discarded.

In both cases every active edge whose remainder contains a *saturated* test set is discarded as
well; this is what keeps the degrees of the output family below the new ceilings `Dnew`.

## Main definitions

* `AsymmetricContainers.Round` bundles the data of a round.  It never mentions the independent
  set: that is an argument to `Round.step`, `Round.run` and `Round.final`, which is what makes a
  round's queries a function of the answers it has recorded.
* `Round.interrogation` presents a round as a `HypergraphContainers.Interrogation`, which is
  where its determinacy, `Round.final_congr`, comes from.
* `Round.step` is one query, `Round.run` iterates it and `Round.final` runs it to the end.
* `Round.Ok Hit` collects the hypotheses of a round and `Round.Inv I` the invariants its
  iteration maintains against the independent set `I`.
-/

open Finset HypergraphContainers

namespace AsymmetricContainers

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The state of a round: the positive answers `S`, the negative answers `W`, the still active
edges `A`, the already linked edges `G`, and the saturated test sets `M`. -/
structure RState (α : Type*) where
  /-- The vertices queried positively so far in this round. -/
  S : Finset α
  /-- The vertices queried negatively so far in this round. -/
  W : Finset α
  /-- The edges that are still active. -/
  A : Finset (Finset α)
  /-- The edges that have been linked, i.e. passed to the next level. -/
  G : Finset (Finset α)
  /-- The test sets that have become saturated. -/
  M : Finset (Finset α)

open scoped Classical in
/-- A canonical element of a finset, as a singleton, or `∅` if the finset is empty. -/
noncomputable def pickOne (s : Finset α) : Finset α := if h : s.Nonempty then {h.choose} else ∅

omit [DecidableEq α] in
lemma pickOne_subset (s : Finset α) : pickOne s ⊆ s := by
  unfold pickOne; split_ifs with h
  · simpa using h.choose_spec
  · exact empty_subset _

omit [DecidableEq α] in
lemma pickOne_eq (s : Finset α) : pickOne s = ∅ ∨ ∃ u, pickOne s = {u} := by
  unfold pickOne; split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

omit [DecidableEq α] in
lemma pickOne_nonempty {s : Finset α} (h : s.Nonempty) : (pickOne s).Nonempty := by
  unfold pickOne; rw [dif_pos h]; exact singleton_nonempty _

/-- The data of one round of the descent.  It does not mention the independent set answering the
queries: that is supplied when the round is run, which is what makes the queries a function of
the recorded answers alone. -/
structure Round (α : Type*) [DecidableEq α] (n : ℕ) where
  /-- The vertex classes. -/
  C : Classes α n
  /-- The coordinate lowered by this round. -/
  c : Coord n
  /-- The fingerprint accumulated before this round. -/
  P : Finset α
  /-- The fingerprint budget of a round. -/
  b : ℕ
  /-- The parameter `m`. -/
  m : ℕ
  /-- The profile level reached after the round. -/
  xnew : Prof n
  /-- The degree ceilings at the current level. -/
  Dold : Prof n → ℝ
  /-- The degree ceilings at the next level. -/
  Dnew : Prof n → ℝ
  /-- The incoming family of edges. -/
  G0 : Finset (Finset α)

/-- The hypotheses under which a round behaves as intended, `Hit` being a set that every
incoming remainder is required to meet. -/
structure Round.Ok [DecidableEq α] (Ω : Round α n) (Hit : Finset α) : Prop where
  /-- The lowered coordinate is exhausted at the new level. -/
  c_notMem : ∀ i, Ω.c = some i → i ∉ Ω.xnew.1
  /-- Ceilings are nonnegative. -/
  Dold_nonneg : ∀ z, 0 ≤ Ω.Dold z
  /-- A single positive query raises a degree by at most half of the new ceiling. -/
  Dnew_lower : ∀ z, 2 * Ω.Dold (addC Ω.c z) ≤ Ω.Dnew z
  /-- The new ceiling is at least `b / wᵢ` times the old one. -/
  Dnew_scale : ∀ z, ((Ω.b : ℝ) / Ω.C.wc Ω.m Ω.c) * Ω.Dold z ≤ Ω.Dnew z
  /-- Edges are sets of vertices. -/
  G0_subset : ∀ E ∈ Ω.G0, E ⊆ Ω.C.all
  /-- Edges meet each early class at most once. -/
  G0_thin : ∀ E ∈ Ω.G0, Ω.C.Thin E
  /-- Remainders have profile at most the current level. -/
  G0_prof : ∀ E ∈ Ω.G0, Ω.C.pf (E \ Ω.P) ≤ addC Ω.c Ω.xnew
  /-- The hitting set lies in the queried class. -/
  Hit_subset : Hit ⊆ Ω.C.cls Ω.c
  /-- The hitting set is not larger than the scale of the queried coordinate. -/
  Hit_card : Hit.card ≤ Ω.C.wc Ω.m Ω.c
  /-- Every incoming remainder meets the hitting set. -/
  G0_meets : ∀ E ∈ Ω.G0, ((E \ Ω.P) ∩ Hit).Nonempty
  /-- The degrees of the incoming family are below the current ceilings. -/
  G0_deg : ∀ T ⊆ Ω.C.all, Ω.C.Thin T → T.Nonempty → Ω.C.pf T ≤ addC Ω.c Ω.xnew →
    (deg Ω.G0 Ω.P T : ℝ) ≤ Ω.Dold (Ω.C.pf T)

namespace Round

variable (Ω : Round α n)

/-- The degree of a vertex in the active family, computed on remainders. -/
def degA (st : RState α) (v : α) : ℕ := deg st.A Ω.P {v}

/-- The degree of a test set in the linked family, taking this round's answers into account. -/
def dcur (st : RState α) (T : Finset α) : ℕ := deg st.G (Ω.P ∪ st.S) T

/-- The degree of a test set in the linked family, ignoring this round's answers. -/
def chk (st : RState α) (T : Finset α) : ℕ := deg st.G Ω.P T

open scoped Classical in
/-- The test sets whose saturation is monitored. -/
noncomputable def cands : Finset (Finset α) :=
  Ω.C.all.powerset.filter fun T => T.Nonempty ∧ Ω.C.Thin T ∧ Ω.C.pf T ≤ Ω.xnew

/-- A test set is *saturated* for a linked family `G` and a set `S` of positive answers once one
more positive query could push its degree above the new ceiling. -/
def SaturatedAt (G : Finset (Finset α)) (S T : Finset α) : Prop :=
  Ω.Dnew (Ω.C.pf T) < (deg G (Ω.P ∪ S) T : ℝ) + Ω.Dold (addC Ω.c (Ω.C.pf T))

/-- A test set is *saturated* in a state. -/
def Saturated (st : RState α) (T : Finset α) : Prop := Ω.SaturatedAt st.G st.S T

lemma saturated_def (st : RState α) (T : Finset α) :
    Ω.Saturated st T ↔ Ω.SaturatedAt st.G st.S T := Iff.rfl

/-- The vertices of the queried class of maximum degree in the active family. -/
def argmaxSet (st : RState α) : Finset α :=
  (Ω.C.cls Ω.c).filter fun v => ∀ u ∈ Ω.C.cls Ω.c, Ω.degA st u ≤ Ω.degA st v

/-- The vertex queried at the current step, as a set with at most one element. -/
noncomputable def pick (st : RState α) : Finset α := pickOne (Ω.argmaxSet st)

open scoped Classical in
/-- The active edges met by the queried vertex. -/
noncomputable def hitEdges (st : RState α) : Finset (Finset α) :=
  st.A.filter fun E => ∃ u ∈ Ω.pick st, u ∈ E \ Ω.P

open scoped Classical in
/-- The saturated test sets after a query that leaves the linked family `G` and the positive
answers `S`. -/
noncomputable def stepM' (st : RState α) (G : Finset (Finset α)) (S : Finset α) :
    Finset (Finset α) :=
  st.M ∪ Ω.cands.filter fun T => Ω.SaturatedAt G S T

open scoped Classical in
/-- The state after a query that leaves the answers `S` and `W` and the linked family `G`: the
edges met by the query leave the active family, as does every active edge whose remainder
contains a newly saturated test set. -/
noncomputable def next (st : RState α) (S W : Finset α) (G : Finset (Finset α)) : RState α where
  S := S
  W := W
  A := (st.A \ Ω.hitEdges st).filter fun E => ∀ T ∈ Ω.stepM' st G S, ¬ T ⊆ E \ Ω.P
  G := G
  M := Ω.stepM' st G S

/-- The state after a positive answer: the queried vertex joins the fingerprint and the active
edges through it are linked. -/
noncomputable def yes (st : RState α) : RState α :=
  Ω.next st (st.S ∪ Ω.pick st) st.W (st.G ∪ Ω.hitEdges st)

/-- The state after a negative answer: the queried vertex is recorded and the active edges
through it are discarded. -/
noncomputable def no (st : RState α) : RState α := Ω.next st st.S (st.W ∪ Ω.pick st) st.G

lemma yes_S (st : RState α) : (Ω.yes st).S = st.S ∪ Ω.pick st := rfl
lemma yes_W (st : RState α) : (Ω.yes st).W = st.W := rfl
lemma yes_G (st : RState α) : (Ω.yes st).G = st.G ∪ Ω.hitEdges st := rfl
lemma no_S (st : RState α) : (Ω.no st).S = st.S := rfl
lemma no_W (st : RState α) : (Ω.no st).W = st.W ∪ Ω.pick st := rfl
lemma no_G (st : RState α) : (Ω.no st).G = st.G := rfl

/-- The round stops when no edge is active or the fingerprint budget is exhausted. -/
def Stop (st : RState α) : Prop := st.A = ∅ ∨ Ω.b ≤ st.S.card

/-- One round of the descent, as an interrogation: it probes the current maximum-degree vertex of
the class `cls c`, links or discards the active edges through it, and discards every active edge
whose remainder contains a saturated test set. -/
noncomputable def interrogation : Interrogation (RState α) α where
  probe := Ω.pick
  Stop := Ω.Stop
  yes := Ω.yes
  no := Ω.no
  ans := RState.S
  probe_subset _ := subset_union_right
  ans_mono_yes _ := subset_union_left
  ans_mono_no _ := subset_rfl

lemma interrogation_yes : Ω.interrogation.yes = Ω.yes := rfl
lemma interrogation_no : Ω.interrogation.no = Ω.no := rfl

/-- The state at the beginning of a round. -/
def init : RState α := ⟨∅, ∅, Ω.G0, ∅, ∅⟩

@[simp] lemma init_S : Ω.init.S = ∅ := rfl
@[simp] lemma init_W : Ω.init.W = ∅ := rfl
@[simp] lemma init_A : Ω.init.A = Ω.G0 := rfl
@[simp] lemma init_G : Ω.init.G = ∅ := rfl
@[simp] lemma init_M : Ω.init.M = ∅ := rfl

/-! ### Elementary properties of a query -/

lemma mem_cands {T : Finset α} :
    T ∈ Ω.cands ↔ T ⊆ Ω.C.all ∧ T.Nonempty ∧ Ω.C.Thin T ∧ Ω.C.pf T ≤ Ω.xnew := by
  simp only [cands, mem_filter, mem_powerset]

lemma pick_subset_argmax (st : RState α) : Ω.pick st ⊆ Ω.argmaxSet st := pickOne_subset _

lemma argmaxSet_subset (st : RState α) : Ω.argmaxSet st ⊆ Ω.C.cls Ω.c := filter_subset _ _

lemma pick_subset_cls (st : RState α) : Ω.pick st ⊆ Ω.C.cls Ω.c :=
  (Ω.pick_subset_argmax st).trans (Ω.argmaxSet_subset st)

lemma pick_max {st : RState α} {u : α} (hu : u ∈ Ω.pick st) {v : α} (hv : v ∈ Ω.C.cls Ω.c) :
    Ω.degA st v ≤ Ω.degA st u := (mem_filter.1 (Ω.pick_subset_argmax st hu)).2 v hv

lemma exists_pick_eq (st : RState α) : Ω.pick st = ∅ ∨ ∃ u, Ω.pick st = {u} :=
  pickOne_eq _

lemma pick_nonempty {st : RState α} (h : (Ω.C.cls Ω.c).Nonempty) : (Ω.pick st).Nonempty := by
  refine pickOne_nonempty ?_
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (Ω.C.cls Ω.c) (Ω.degA st) h
  exact ⟨v, mem_filter.2 ⟨hv, hmax⟩⟩

lemma hitEdges_subset (st : RState α) : Ω.hitEdges st ⊆ st.A := filter_subset _ _

open scoped Classical in
lemma mem_hitEdges {st : RState α} {E : Finset α} :
    E ∈ Ω.hitEdges st ↔ E ∈ st.A ∧ ∃ u ∈ Ω.pick st, u ∈ E \ Ω.P := mem_filter

lemma degA_def (st : RState α) (v : α) : Ω.degA st v = deg st.A Ω.P {v} := rfl

lemma dcur_def (st : RState α) (T : Finset α) : Ω.dcur st T = deg st.G (Ω.P ∪ st.S) T := rfl

lemma chk_def (st : RState α) (T : Finset α) : Ω.chk st T = deg st.G Ω.P T := rfl

lemma degA_eq_card {st : RState α} {u : α} :
    Ω.degA st u = (st.A.filter fun E => u ∈ E \ Ω.P).card := by
  simp [degA, deg]

open scoped Classical in
lemma card_hitEdges {st : RState α} {u : α} (hu : Ω.pick st = {u}) :
    (Ω.hitEdges st).card = Ω.degA st u := by
  rw [degA_eq_card]
  congr 1
  simp [hitEdges, hu]

lemma hitEdges_eq' {Ω : Round α n} {st : RState α} {u : α} (hu : Ω.pick st = {u}) :
    Ω.hitEdges st = st.A.filter fun E => u ∈ E \ Ω.P := by
  simp [hitEdges, hu]

/-! ### One query against an independent set -/

open scoped Classical in
/-- The positive answers after the current step, when `I` answers the queries. -/
noncomputable def stepS (I : Finset α) (st : RState α) : Finset α :=
  if Ω.pick st ⊆ I then st.S ∪ Ω.pick st else st.S

open scoped Classical in
/-- The negative answers after the current step, when `I` answers the queries. -/
noncomputable def stepW (I : Finset α) (st : RState α) : Finset α :=
  if Ω.pick st ⊆ I then st.W else st.W ∪ Ω.pick st

open scoped Classical in
/-- The linked family after the current step, when `I` answers the queries. -/
noncomputable def stepG (I : Finset α) (st : RState α) : Finset (Finset α) :=
  if Ω.pick st ⊆ I then st.G ∪ Ω.hitEdges st else st.G

/-- The saturated test sets after the current step, when `I` answers the queries. -/
noncomputable def stepM (I : Finset α) (st : RState α) : Finset (Finset α) :=
  Ω.stepM' st (Ω.stepG I st) (Ω.stepS I st)

open scoped Classical in
/-- One query of the round, answered by `I`: query the current maximum-degree vertex of the class
`cls c`, link or discard the active edges through it, and discard every active edge whose
remainder contains a saturated test set. -/
noncomputable def step (I : Finset α) (st : RState α) : RState α :=
  if Ω.pick st ⊆ I then Ω.yes st else Ω.no st

open scoped Classical in
/-- The round: iterate `step` until `Stop` holds, using `k` as a fuel bound. -/
noncomputable def run (Ω : Round α n) (I : Finset α) : ℕ → RState α → RState α
  | 0, st => st
  | k + 1, st => if Ω.Stop st then st else run Ω I k (Ω.step I st)

/-- The state at the end of a round answered by the independent set `I`. -/
noncomputable def final (I : Finset α) : RState α := Ω.run I Ω.G0.card Ω.init

open scoped Classical in
lemma stepS_pos {Ω : Round α n} {I : Finset α} {st : RState α} (hI : Ω.pick st ⊆ I) :
    Ω.stepS I st = st.S ∪ Ω.pick st := by
  unfold stepS; exact if_pos hI

open scoped Classical in
lemma stepS_neg {Ω : Round α n} {I : Finset α} {st : RState α} (hI : ¬ Ω.pick st ⊆ I) :
    Ω.stepS I st = st.S := by
  unfold stepS; exact if_neg hI

open scoped Classical in
lemma stepW_pos {Ω : Round α n} {I : Finset α} {st : RState α} (hI : Ω.pick st ⊆ I) :
    Ω.stepW I st = st.W := by
  unfold stepW; exact if_pos hI

open scoped Classical in
lemma stepW_neg {Ω : Round α n} {I : Finset α} {st : RState α} (hI : ¬ Ω.pick st ⊆ I) :
    Ω.stepW I st = st.W ∪ Ω.pick st := by
  unfold stepW; exact if_neg hI

open scoped Classical in
lemma stepG_pos {Ω : Round α n} {I : Finset α} {st : RState α} (hI : Ω.pick st ⊆ I) :
    Ω.stepG I st = st.G ∪ Ω.hitEdges st := by
  unfold stepG; exact if_pos hI

open scoped Classical in
lemma stepG_neg {Ω : Round α n} {I : Finset α} {st : RState α} (hI : ¬ Ω.pick st ⊆ I) :
    Ω.stepG I st = st.G := by
  unfold stepG; exact if_neg hI

open scoped Classical in
lemma step_pos {Ω : Round α n} {I : Finset α} {st : RState α} (hI : Ω.pick st ⊆ I) :
    Ω.step I st = Ω.yes st := by
  unfold step; exact if_pos hI

open scoped Classical in
lemma step_neg {Ω : Round α n} {I : Finset α} {st : RState α} (hI : ¬ Ω.pick st ⊆ I) :
    Ω.step I st = Ω.no st := by
  unfold step; exact if_neg hI

@[simp] lemma step_S (I : Finset α) (st : RState α) : (Ω.step I st).S = Ω.stepS I st := by
  by_cases hI : Ω.pick st ⊆ I
  · rw [step_pos hI, stepS_pos hI, yes_S]
  · rw [step_neg hI, stepS_neg hI, no_S]

@[simp] lemma step_W (I : Finset α) (st : RState α) : (Ω.step I st).W = Ω.stepW I st := by
  by_cases hI : Ω.pick st ⊆ I
  · rw [step_pos hI, stepW_pos hI, yes_W]
  · rw [step_neg hI, stepW_neg hI, no_W]

@[simp] lemma step_G (I : Finset α) (st : RState α) : (Ω.step I st).G = Ω.stepG I st := by
  by_cases hI : Ω.pick st ⊆ I
  · rw [step_pos hI, stepG_pos hI, yes_G]
  · rw [step_neg hI, stepG_neg hI, no_G]

@[simp] lemma step_M (I : Finset α) (st : RState α) : (Ω.step I st).M = Ω.stepM I st := by
  rw [stepM]
  by_cases hI : Ω.pick st ⊆ I
  · rw [step_pos hI, stepG_pos hI, stepS_pos hI]; rfl
  · rw [step_neg hI, stepG_neg hI, stepS_neg hI]; rfl

open scoped Classical in
lemma step_A (I : Finset α) (st : RState α) :
    (Ω.step I st).A =
      (st.A \ Ω.hitEdges st).filter fun E => ∀ T ∈ Ω.stepM I st, ¬ T ⊆ E \ Ω.P := by
  rw [stepM]
  by_cases hI : Ω.pick st ⊆ I
  · rw [step_pos hI, stepG_pos hI, stepS_pos hI]; rfl
  · rw [step_neg hI, stepG_neg hI, stepS_neg hI]; rfl

/-! ### Elementary properties of a step -/

lemma step_A_subset (I : Finset α) (st : RState α) : (Ω.step I st).A ⊆ st.A := by
  rw [step_A]
  exact (filter_subset _ _).trans sdiff_subset

lemma subset_stepS (I : Finset α) (st : RState α) : st.S ⊆ Ω.stepS I st := by
  by_cases hI : Ω.pick st ⊆ I
  · rw [stepS_pos hI]; exact subset_union_left
  · rw [stepS_neg hI]

lemma subset_stepW (I : Finset α) (st : RState α) : st.W ⊆ Ω.stepW I st := by
  by_cases hI : Ω.pick st ⊆ I
  · rw [stepW_pos hI]
  · rw [stepW_neg hI]; exact subset_union_left

lemma subset_stepG (I : Finset α) (st : RState α) : st.G ⊆ Ω.stepG I st := by
  by_cases hI : Ω.pick st ⊆ I
  · rw [stepG_pos hI]; exact subset_union_left
  · rw [stepG_neg hI]

open scoped Classical in
lemma subset_stepM (I : Finset α) (st : RState α) : st.M ⊆ Ω.stepM I st := by
  rw [stepM, stepM']; exact subset_union_left

lemma stepG_subset (I : Finset α) (st : RState α) : Ω.stepG I st ⊆ st.G ∪ Ω.hitEdges st := by
  by_cases hI : Ω.pick st ⊆ I
  · rw [stepG_pos hI]
  · rw [stepG_neg hI]; exact subset_union_left

open scoped Classical in
lemma stepM_subset_cands {I : Finset α} {st : RState α} (h : st.M ⊆ Ω.cands) :
    Ω.stepM I st ⊆ Ω.cands := by
  rw [stepM, stepM']; exact union_subset h (filter_subset _ _)

lemma dcur_step (I : Finset α) (st : RState α) (T : Finset α) :
    Ω.dcur (Ω.step I st) T = deg (Ω.stepG I st) (Ω.P ∪ Ω.stepS I st) T := by
  rw [dcur_def, step_G, step_S]

lemma chk_step (I : Finset α) (st : RState α) (T : Finset α) :
    Ω.chk (Ω.step I st) T = deg (Ω.stepG I st) Ω.P T := by
  rw [chk_def, step_G]

lemma saturated_step (I : Finset α) (st : RState α) (T : Finset α) :
    Ω.Saturated (Ω.step I st) T ↔ Ω.SaturatedAt (Ω.stepG I st) (Ω.stepS I st) T := by
  rw [saturated_def, step_G, step_S]

open scoped Classical in
lemma mem_stepM {I : Finset α} {st : RState α} {T : Finset α} :
    T ∈ Ω.stepM I st ↔
      T ∈ st.M ∨ (T ∈ Ω.cands ∧ Ω.SaturatedAt (Ω.stepG I st) (Ω.stepS I st) T) := by
  rw [stepM, stepM', mem_union, mem_filter]

open scoped Classical in
lemma mem_step_A {I : Finset α} {st : RState α} {E : Finset α} :
    E ∈ (Ω.step I st).A ↔
      (E ∈ st.A ∧ E ∉ Ω.hitEdges st) ∧ ∀ T ∈ Ω.stepM I st, ¬ T ⊆ E \ Ω.P := by
  rw [step_A, mem_filter, mem_sdiff]

attribute [irreducible] cands pick hitEdges stepS stepW stepG stepM step

variable {Ω : Round α n} {I Hit : Finset α}

lemma Dnew_nonneg (hΩ : Ω.Ok Hit) (z : Prof n) : 0 ≤ Ω.Dnew z := by
  have h1 := hΩ.Dnew_lower z
  have h2 := hΩ.Dold_nonneg (addC Ω.c z)
  linarith

/-- The profile of the queried vertex added to a test set. -/
lemma pf_insert_pick (hΩ : Ω.Ok Hit) {u : α} {T : Finset α} (hu : u ∈ Ω.C.cls Ω.c) (huT : u ∉ T)
    (hthin : Ω.C.Thin T) (hprof : Ω.C.pf T ≤ Ω.xnew) :
    Ω.C.pf (insert u T) = addC Ω.c (Ω.C.pf T) ∧ Ω.C.Thin (insert u T) := by
  cases hc : Ω.c with
  | some i =>
      rw [hc, Classes.cls_some] at hu
      have hi : i ∉ (Ω.C.pf T).1 := fun hmem => hΩ.c_notMem i hc (hprof.1 hmem)
      have hTi : T ∩ Ω.C.V i = ∅ := by
        by_contra hne
        exact hi (Ω.C.mem_pf_fst.2 (nonempty_of_ne_empty hne))
      exact ⟨Ω.C.pf_insert_V hu, hthin.insert_V hu hTi⟩
  | none =>
      rw [hc, Classes.cls_none] at hu
      exact ⟨Ω.C.pf_insert_Vl hu huT, hthin.insert_Vl hu⟩

/-! ### The invariants of a round -/

/-- The invariants maintained by the iteration of `step`. -/
structure Inv (I : Finset α) (st : RState α) : Prop where
  /-- Active edges come from the incoming family. -/
  A_sub : st.A ⊆ Ω.G0
  /-- Linked edges come from the incoming family. -/
  G_sub : st.G ⊆ Ω.G0
  /-- No edge is both active and linked. -/
  AG_disj : Disjoint st.A st.G
  /-- Positive answers are vertices of the independent set. -/
  S_sub_I : st.S ⊆ I
  /-- Positive answers are vertices of the queried class. -/
  S_sub_cls : st.S ⊆ Ω.C.cls Ω.c
  /-- Positive answers were not already recorded. -/
  S_disj_P : Disjoint st.S Ω.P
  /-- The fingerprint budget is respected. -/
  S_card : st.S.card ≤ Ω.b
  /-- Negative answers are vertices of the queried class. -/
  W_sub_cls : st.W ⊆ Ω.C.cls Ω.c
  /-- Negative answers are outside the independent set. -/
  W_disj_I : Disjoint st.W I
  /-- A linked edge has lost a vertex to the fingerprint. -/
  G_meets : ∀ E ∈ st.G, ((E \ Ω.P) ∩ st.S).Nonempty
  /-- Saturated sets are test sets. -/
  M_sub : st.M ⊆ Ω.cands
  /-- No active edge contains a saturated test set. -/
  M_kill : ∀ E ∈ st.A, ∀ T ∈ st.M, ¬ T ⊆ E \ Ω.P
  /-- Every saturated test set has been recorded. -/
  M_sat : ∀ T ∈ Ω.cands, Ω.Saturated st T → T ∈ st.M
  /-- A recorded test set has large degree in the linked family. -/
  M_big : ∀ T ∈ st.M, Ω.Dnew (Ω.C.pf T) ≤ 2 * (Ω.chk st T : ℝ)
  /-- The degrees of the linked family are below the new ceilings. -/
  degInv : ∀ T ∈ Ω.cands, (Ω.dcur st T : ℝ) ≤ Ω.Dnew (Ω.C.pf T)
  /-- Maximum-degree queries: each positive answer linked at least as many edges as the current
  degree of any vertex of the queried class. -/
  count : ∀ v ∈ Ω.C.cls Ω.c, st.S.card * Ω.degA st v ≤ st.G.card
  /-- Every incoming edge is active, linked, met by a negative answer, or contains a saturated
  test set. -/
  cover : ∀ E ∈ Ω.G0, E ∈ st.A ∨ E ∈ st.G ∨ (∃ u ∈ st.W, u ∈ E \ Ω.P) ∨
    ∃ T ∈ st.M, T ⊆ E \ Ω.P

lemma inv_init (hΩ : Ω.Ok Hit) : Ω.Inv I Ω.init := by
  refine ⟨subset_rfl, empty_subset _, disjoint_empty_right _, empty_subset _, empty_subset _,
    disjoint_empty_left _, Nat.zero_le _, empty_subset _, disjoint_empty_left _, ?_,
    empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro T _ hsat
    exfalso
    have h1 := hΩ.Dnew_lower (Ω.C.pf T)
    have h2 := hΩ.Dold_nonneg (addC Ω.c (Ω.C.pf T))
    simp only [Saturated, SaturatedAt, init_G, init_S, deg_empty, Nat.cast_zero,
      zero_add] at hsat
    linarith
  · simp
  · intro T _
    simpa [dcur] using Ω.Dnew_nonneg hΩ (Ω.C.pf T)
  · simp
  · intro E hE
    exact Or.inl hE

/-! ### One step preserves the invariants -/

lemma exists_pick_pos {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) (hstop : ¬ Ω.Stop st) :
    ∃ u, Ω.pick st = {u} ∧ u ∈ Ω.C.cls Ω.c ∧ 1 ≤ Ω.degA st u ∧ u ∉ Ω.P := by
  obtain ⟨hA, _⟩ := not_or.1 hstop
  obtain ⟨E, hE⟩ := nonempty_of_ne_empty hA
  obtain ⟨v, hv⟩ := hΩ.G0_meets E (h.A_sub hE)
  rw [mem_inter] at hv
  have hvcls : v ∈ Ω.C.cls Ω.c := hΩ.Hit_subset hv.2
  obtain (hemp | ⟨u, hu⟩) := Ω.exists_pick_eq st
  · exact absurd (Ω.pick_nonempty (st := st) ⟨v, hvcls⟩) (by rw [hemp]; simp)
  refine ⟨u, hu, Ω.pick_subset_cls st (by rw [hu]; exact mem_singleton_self u), ?_, ?_⟩
  · refine le_trans ?_ (Ω.pick_max (by rw [hu]; exact mem_singleton_self u) hvcls)
    rw [degA_eq_card, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    exact ⟨E, mem_filter.2 ⟨hE, hv.1⟩⟩
  · have h1 : 1 ≤ Ω.degA st u := by
      refine le_trans ?_ (Ω.pick_max (by rw [hu]; exact mem_singleton_self u) hvcls)
      rw [degA_eq_card, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
      exact ⟨E, mem_filter.2 ⟨hE, hv.1⟩⟩
    rw [degA_eq_card, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos] at h1
    obtain ⟨E', hE'⟩ := h1
    exact (mem_sdiff.1 (mem_filter.1 hE').2).2

lemma dcur_step_le {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) {u : α}
    (hpick : Ω.pick st = {u}) (hucls : u ∈ Ω.C.cls Ω.c) {T : Finset α} (hT : T ∈ Ω.cands) :
    (Ω.dcur (Ω.step I st) T : ℝ) ≤ Ω.Dnew (Ω.C.pf T) := by
  by_cases hI : Ω.pick st ⊆ I
  · have hG : Ω.stepG I st = st.G ∪ Ω.hitEdges st := stepG_pos hI
    have hS : Ω.stepS I st = st.S ∪ Ω.pick st := stepS_pos hI
    have hPS : Ω.P ∪ st.S ⊆ Ω.P ∪ Ω.stepS I st :=
      union_subset_union subset_rfl (Ω.subset_stepS I st)
    have key : Ω.dcur (Ω.step I st) T ≤
        Ω.dcur st T + deg (Ω.hitEdges st) (Ω.P ∪ Ω.stepS I st) T := by
      rw [dcur_step, hG]
      exact le_trans (deg_union_le _ _ _ _)
        (Nat.add_le_add_right (deg_mono_removed hPS) _)
    have hsub : ∀ E ∈ Ω.hitEdges st, T ⊆ E \ (Ω.P ∪ Ω.stepS I st) → u ∈ E \ Ω.P ∧ E ∈ Ω.G0 := by
      intro E hE _
      rw [hitEdges_eq' hpick, mem_filter] at hE
      exact ⟨hE.2, h.A_sub hE.1⟩
    have hbound : (deg (Ω.hitEdges st) (Ω.P ∪ Ω.stepS I st) T : ℝ) ≤
        Ω.Dold (addC Ω.c (Ω.C.pf T)) := by
      by_cases huT : u ∈ T
      · have hz : deg (Ω.hitEdges st) (Ω.P ∪ Ω.stepS I st) T = 0 := by
          rw [deg, card_eq_zero, filter_eq_empty_iff]
          intro E _ hcon
          have : u ∈ E \ (Ω.P ∪ Ω.stepS I st) := hcon huT
          rw [mem_sdiff, mem_union] at this
          exact this.2 (Or.inr (hS ▸ mem_union_right _ (hpick ▸ mem_singleton_self u)))
        rw [hz]
        exact_mod_cast hΩ.Dold_nonneg _
      · obtain ⟨hTall, hTne, hTthin, hTprof⟩ := Ω.mem_cands.1 hT
        obtain ⟨hpfeq, hthin'⟩ := Ω.pf_insert_pick hΩ hucls huT hTthin hTprof
        have h1 : deg (Ω.hitEdges st) (Ω.P ∪ Ω.stepS I st) T ≤ deg Ω.G0 Ω.P (insert u T) := by
          refine card_le_card fun E hE => ?_
          rw [mem_filter] at hE
          obtain ⟨huE, hEG⟩ := hsub E hE.1 hE.2
          refine mem_filter.2 ⟨hEG, insert_subset huE (hE.2.trans ?_)⟩
          exact sdiff_subset_sdiff subset_rfl subset_union_left
        have h2 : (deg Ω.G0 Ω.P (insert u T) : ℝ) ≤ Ω.Dold (Ω.C.pf (insert u T)) := by
          refine hΩ.G0_deg _ (insert_subset (Ω.C.cls_subset_all Ω.c hucls) hTall) hthin'
            (insert_nonempty _ _) ?_
          rw [hpfeq]
          exact addC_mono Ω.c hTprof
        rw [hpfeq] at h2
        exact le_trans (by exact_mod_cast h1) h2
    by_cases hex : ∃ E ∈ st.A, T ⊆ E \ Ω.P
    · obtain ⟨E₀, hE₀A, hE₀T⟩ := hex
      have hnotM : T ∉ st.M := fun hTM => h.M_kill E₀ hE₀A T hTM hE₀T
      have hnsat : (Ω.dcur st T : ℝ) + Ω.Dold (addC Ω.c (Ω.C.pf T)) ≤ Ω.Dnew (Ω.C.pf T) := by
        by_contra hc
        push Not at hc
        exact hnotM (h.M_sat T hT hc)
      have hk : (Ω.dcur (Ω.step I st) T : ℝ) ≤
          (Ω.dcur st T : ℝ) + (deg (Ω.hitEdges st) (Ω.P ∪ Ω.stepS I st) T : ℝ) := by
        exact_mod_cast key
      exact le_trans hk (by linarith [hnsat, hbound])
    · have hz : deg (Ω.hitEdges st) (Ω.P ∪ Ω.stepS I st) T = 0 := by
        rw [deg, card_eq_zero, filter_eq_empty_iff]
        intro E hE hcon
        exact hex ⟨E, Ω.hitEdges_subset st hE,
          hcon.trans (sdiff_subset_sdiff subset_rfl subset_union_left)⟩
      have hk : (Ω.dcur (Ω.step I st) T : ℝ) ≤ (Ω.dcur st T : ℝ) := by
        rw [hz] at key; exact_mod_cast key
      exact le_trans hk (h.degInv T hT)
  · have hG : Ω.stepG I st = st.G := stepG_neg hI
    have hS : Ω.stepS I st = st.S := stepS_neg hI
    have : Ω.dcur (Ω.step I st) T = Ω.dcur st T := by
      rw [dcur_step, hG, hS, dcur_def]
    rw [this]
    exact h.degInv T hT

lemma chk_mono_step {Ω : Round α n} {st : RState α} (T : Finset α) :
    Ω.chk st T ≤ Ω.chk (Ω.step I st) T := by
  rw [chk_def, chk_step]
  exact deg_mono_family (Ω.subset_stepG I st) _ _

open scoped Classical in
lemma M_big_step {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) :
    ∀ T ∈ (Ω.step I st).M, Ω.Dnew (Ω.C.pf T) ≤ 2 * (Ω.chk (Ω.step I st) T : ℝ) := by
  intro T hT
  rw [step_M, mem_stepM] at hT
  rcases hT with hT | hT
  · refine le_trans (h.M_big T hT) ?_
    have h2 : (Ω.chk st T : ℝ) ≤ (Ω.chk (Ω.step I st) T : ℝ) := by
      exact_mod_cast chk_mono_step (Ω := Ω) (st := st) T
    linarith
  · have hsat : Ω.Dnew (Ω.C.pf T) <
        (deg (Ω.stepG I st) (Ω.P ∪ Ω.stepS I st) T : ℝ) + Ω.Dold (addC Ω.c (Ω.C.pf T)) := hT.2
    have hhalf := hΩ.Dnew_lower (Ω.C.pf T)
    have hle : (deg (Ω.stepG I st) (Ω.P ∪ Ω.stepS I st) T : ℝ) ≤ (Ω.chk (Ω.step I st) T : ℝ) := by
      rw [chk_step]
      exact_mod_cast deg_mono_removed (𝓕 := Ω.stepG I st) (subset_union_left (s₂ := Ω.stepS I st))
    linarith

/-- One query preserves the invariants. -/
theorem Inv.step {st : RState α} (h : Ω.Inv I st) (hΩ : Ω.Ok Hit) (hstop : ¬ Ω.Stop st) :
    Ω.Inv I (Ω.step I st) := by
  obtain ⟨u, hpick, hucls, hdeg1, hunotP⟩ := exists_pick_pos hΩ h hstop
  have hbcard : st.S.card < Ω.b := lt_of_not_ge (not_or.1 hstop).2
  have hpicksub : Ω.pick st ⊆ Ω.C.cls Ω.c := Ω.pick_subset_cls st
  have hpickcard : (Ω.pick st).card = 1 := by rw [hpick]; simp
  have hupick : u ∈ Ω.pick st := by rw [hpick]; exact mem_singleton_self u
  have hAsub : (Ω.step I st).A ⊆ st.A \ Ω.hitEdges st := by
    intro E hE
    rw [mem_step_A] at hE
    exact mem_sdiff.2 hE.1
  have hGsub : Ω.stepG I st ⊆ st.G ∪ Ω.hitEdges st := Ω.stepG_subset I st
  have hBG0 : Ω.hitEdges st ⊆ Ω.G0 := (Ω.hitEdges_subset st).trans h.A_sub
  have hSsub : Ω.stepS I st ⊆ st.S ∪ Ω.pick st := by
    by_cases hI : Ω.pick st ⊆ I
    · rw [stepS_pos hI]
    · rw [stepS_neg hI]; exact subset_union_left
  have hWsub : Ω.stepW I st ⊆ st.W ∪ Ω.pick st := by
    by_cases hI : Ω.pick st ⊆ I
    · rw [stepW_pos hI]; exact subset_union_left
    · rw [stepW_neg hI]
  have hSS := Ω.subset_stepS I st
  constructor
  case A_sub => exact (Ω.step_A_subset I st).trans h.A_sub
  case G_sub => rw [step_G]; exact hGsub.trans (union_subset h.G_sub hBG0)
  case AG_disj =>
    rw [step_G]
    refine Finset.disjoint_left.2 fun E hE hE' => ?_
    have h1 := hAsub hE
    rw [mem_sdiff] at h1
    rcases mem_union.1 (hGsub hE') with h2 | h2
    · exact (Finset.disjoint_left.1 h.AG_disj h1.1) h2
    · exact h1.2 h2
  case S_sub_I =>
    rw [step_S]
    by_cases hI : Ω.pick st ⊆ I
    · rw [stepS_pos hI]; exact union_subset h.S_sub_I hI
    · rw [stepS_neg hI]; exact h.S_sub_I
  case S_sub_cls =>
    rw [step_S]; exact hSsub.trans (union_subset h.S_sub_cls hpicksub)
  case S_disj_P =>
    rw [step_S]
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    rcases mem_union.1 (hSsub hv) with h1 | h1
    · exact (Finset.disjoint_left.1 h.S_disj_P h1) hv'
    · rw [hpick, mem_singleton] at h1; exact hunotP (h1 ▸ hv')
  case S_card =>
    rw [step_S]
    refine le_trans (le_trans (card_le_card hSsub) (card_union_le _ _)) ?_
    rw [hpickcard]
    omega
  case W_sub_cls =>
    rw [step_W]; exact hWsub.trans (union_subset h.W_sub_cls hpicksub)
  case W_disj_I =>
    rw [step_W]
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    by_cases hI : Ω.pick st ⊆ I
    · rw [stepW_pos hI] at hv
      exact (Finset.disjoint_left.1 h.W_disj_I hv) hv'
    · rw [stepW_neg hI] at hv
      rcases mem_union.1 hv with h1 | h1
      · exact (Finset.disjoint_left.1 h.W_disj_I h1) hv'
      · rw [hpick, mem_singleton] at h1
        refine hI ?_
        rw [hpick, singleton_subset_iff]
        exact h1 ▸ hv'
  case G_meets =>
    rw [step_G, step_S]
    intro E hE
    by_cases hI : Ω.pick st ⊆ I
    · rw [stepG_pos hI] at hE
      rcases mem_union.1 hE with h1 | h1
      · obtain ⟨v, hv⟩ := h.G_meets E h1
        exact ⟨v, mem_inter.2 ⟨(mem_inter.1 hv).1, hSS (mem_inter.1 hv).2⟩⟩
      · rw [hitEdges_eq' hpick, mem_filter] at h1
        refine ⟨u, mem_inter.2 ⟨h1.2, ?_⟩⟩
        rw [stepS_pos hI]
        exact mem_union_right _ hupick
    · rw [stepG_neg hI] at hE
      obtain ⟨v, hv⟩ := h.G_meets E hE
      exact ⟨v, mem_inter.2 ⟨(mem_inter.1 hv).1, hSS (mem_inter.1 hv).2⟩⟩
  case M_sub => rw [step_M]; exact Ω.stepM_subset_cands h.M_sub
  case M_kill =>
    intro E hE T hT
    rw [mem_step_A] at hE
    rw [step_M] at hT
    exact hE.2 T hT
  case M_sat =>
    intro T hT hsat
    rw [step_M, mem_stepM]
    exact Or.inr ⟨hT, (Ω.saturated_step I st T).1 hsat⟩
  case M_big => exact M_big_step hΩ h
  case degInv => intro T hT; exact dcur_step_le hΩ h hpick hucls hT
  case count =>
    intro v hv
    have hdegle : Ω.degA (Ω.step I st) v ≤ Ω.degA st v := by
      rw [degA_def, degA_def]
      exact deg_mono_family (Ω.step_A_subset I st) _ _
    by_cases hI : Ω.pick st ⊆ I
    · have hdisj : Disjoint st.G (Ω.hitEdges st) :=
        h.AG_disj.symm.mono_right (Ω.hitEdges_subset st)
      have hcard : (Ω.step I st).G.card = st.G.card + Ω.degA st u := by
        rw [step_G, stepG_pos hI, card_union_of_disjoint hdisj, Ω.card_hitEdges hpick]
      have hScard : (Ω.step I st).S.card ≤ st.S.card + 1 := by
        rw [step_S]
        refine le_trans (le_trans (card_le_card hSsub) (card_union_le _ _)) ?_
        rw [hpickcard]
      have h1 : st.S.card * Ω.degA (Ω.step I st) v ≤ st.G.card :=
        le_trans (Nat.mul_le_mul_left _ hdegle) (h.count v hv)
      have h2 : Ω.degA (Ω.step I st) v ≤ Ω.degA st u :=
        le_trans hdegle (Ω.pick_max hupick hv)
      calc (Ω.step I st).S.card * Ω.degA (Ω.step I st) v
          ≤ (st.S.card + 1) * Ω.degA (Ω.step I st) v := Nat.mul_le_mul_right _ hScard
        _ = st.S.card * Ω.degA (Ω.step I st) v + Ω.degA (Ω.step I st) v := by ring
        _ ≤ st.G.card + Ω.degA st u := Nat.add_le_add h1 h2
        _ = (Ω.step I st).G.card := hcard.symm
    · rw [step_S, step_G, stepG_neg hI, stepS_neg hI]
      exact le_trans (Nat.mul_le_mul_left _ hdegle) (h.count v hv)
  case cover =>
    intro E hE
    have hM : st.M ⊆ (Ω.step I st).M := by rw [step_M]; exact Ω.subset_stepM I st
    have hW : st.W ⊆ (Ω.step I st).W := by rw [step_W]; exact Ω.subset_stepW I st
    have hGG : st.G ⊆ (Ω.step I st).G := by rw [step_G]; exact Ω.subset_stepG I st
    rcases h.cover E hE with h1 | h1 | ⟨v, hv, hv'⟩ | ⟨T, hT, hT'⟩
    · by_cases hkill : ∃ T ∈ (Ω.step I st).M, T ⊆ E \ Ω.P
      · exact Or.inr (Or.inr (Or.inr hkill))
      · push Not at hkill
        by_cases hhit : E ∈ Ω.hitEdges st
        · by_cases hI : Ω.pick st ⊆ I
          · refine Or.inr (Or.inl ?_)
            rw [step_G, stepG_pos hI]
            exact mem_union_right _ hhit
          · refine Or.inr (Or.inr (Or.inl ⟨u, ?_, ?_⟩))
            · rw [step_W, stepW_neg hI]
              exact mem_union_right _ hupick
            · rw [hitEdges_eq' hpick, mem_filter] at hhit
              exact hhit.2
        · refine Or.inl ((Ω.mem_step_A).2 ⟨⟨h1, hhit⟩, fun T hT => hkill T ?_⟩)
          rw [step_M]; exact hT
    · exact Or.inr (Or.inl (hGG h1))
    · exact Or.inr (Or.inr (Or.inl ⟨v, hW hv, hv'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨T, hM hT, hT'⟩))

/-! ### Running the round -/

lemma card_step_A_lt {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) (hstop : ¬ Ω.Stop st) :
    (Ω.step I st).A.card < st.A.card := by
  obtain ⟨u, hpick, hucls, hdeg1, _⟩ := exists_pick_pos hΩ h hstop
  have hBpos : 0 < (Ω.hitEdges st).card := by rw [Ω.card_hitEdges hpick]; exact hdeg1
  have hAsub : (Ω.step I st).A ⊆ st.A \ Ω.hitEdges st := by
    intro E hE
    rw [Ω.mem_step_A] at hE
    exact mem_sdiff.2 hE.1
  have hBA : Ω.hitEdges st ⊆ st.A := Ω.hitEdges_subset st
  obtain ⟨E₀, hE₀⟩ := card_pos.1 hBpos
  refine card_lt_card ((Finset.ssubset_iff_of_subset (Ω.step_A_subset I st)).2 ⟨E₀, hBA hE₀, ?_⟩)
  intro hcon
  exact (mem_sdiff.1 (hAsub hcon)).2 hE₀

lemma inv_run {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) :
    ∀ k, Ω.Inv I (Ω.run I k st) := by
  intro k
  induction k generalizing st with
  | zero => rw [run]; exact h
  | succ k ih =>
      rw [run]
      split_ifs with hs
      · exact h
      · exact ih (h.step hΩ hs)

lemma stop_run {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) :
    ∀ k, st.A.card ≤ k → Ω.Stop (Ω.run I k st) := by
  intro k
  induction k generalizing st with
  | zero =>
      intro hk
      rw [run]
      exact Or.inl (card_eq_zero.1 (Nat.le_zero.1 hk))
  | succ k ih =>
      intro hk
      rw [run]
      split_ifs with hs
      · exact hs
      · exact ih (h.step hΩ hs) (by have := card_step_A_lt hΩ h hs; omega)

/-! ### The counting estimates -/

variable (Ω)

/-- The order of a remainder of an incoming edge. -/
lemma card_rem_le (hΩ : Ω.Ok Hit) {E : Finset α} (hE : E ∈ Ω.G0) :
    (E \ Ω.P).card ≤ sz (addC Ω.c Ω.xnew) :=
  Ω.C.card_le_sz ((sdiff_subset).trans (hΩ.G0_subset E hE))
    ((hΩ.G0_thin E hE).mono sdiff_subset) (hΩ.G0_prof E hE)

/-- The profile of a singleton of the queried class. -/
lemma pf_singleton (hΩ : Ω.Ok Hit) {u : α} (hu : u ∈ Ω.C.cls Ω.c) :
    Ω.C.pf {u} = addC Ω.c (∅, 0) ∧ Ω.C.Thin {u} := by
  have h := Ω.pf_insert_pick hΩ (T := ∅) hu (notMem_empty u) (by simp [Classes.Thin])
    (by rw [Ω.C.pf_empty]; exact ⟨empty_subset _, Nat.zero_le _⟩)
  rw [Ω.C.pf_empty] at h
  simpa using h

lemma deg_singleton_le (hΩ : Ω.Ok Hit) {u : α} (hu : u ∈ Ω.C.cls Ω.c) :
    (deg Ω.G0 Ω.P {u} : ℝ) ≤ Ω.Dold (addC Ω.c (∅, 0)) := by
  obtain ⟨hpf, hthin⟩ := Ω.pf_singleton hΩ hu
  have := hΩ.G0_deg {u} (singleton_subset_iff.2 (Ω.C.cls_subset_all Ω.c hu)) hthin
    (singleton_nonempty u) (by rw [hpf]; exact addC_mono Ω.c ⟨empty_subset _, Nat.zero_le _⟩)
  rwa [hpf] at this

variable {Ω}

lemma card_A_le {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) (hstop : Ω.Stop st) :
    Ω.b * st.A.card ≤ Ω.C.wc Ω.m Ω.c * st.G.card := by
  classical
  rcases hstop with hA | hS
  · rw [hA, card_empty, Nat.mul_zero]; exact Nat.zero_le _
  · have hcomm : ∑ v ∈ Hit, Ω.degA st v
        = ∑ E ∈ st.A, (Hit.filter fun v => v ∈ E \ Ω.P).card := by
      simp only [degA_def, deg, card_filter, singleton_subset_iff]
      exact Finset.sum_comm
    have hpos : ∀ E ∈ st.A, 1 ≤ (Hit.filter fun v => v ∈ E \ Ω.P).card := by
      intro E hE
      obtain ⟨v, hv⟩ := hΩ.G0_meets E (h.A_sub hE)
      rw [mem_inter] at hv
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
      exact ⟨v, mem_filter.2 ⟨hv.2, hv.1⟩⟩
    have h1 : st.A.card ≤ ∑ v ∈ Hit, Ω.degA st v := by
      rw [hcomm]
      calc st.A.card = ∑ _E ∈ st.A, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum hpos
    calc Ω.b * st.A.card ≤ Ω.b * ∑ v ∈ Hit, Ω.degA st v := Nat.mul_le_mul_left _ h1
      _ = ∑ v ∈ Hit, Ω.b * Ω.degA st v := by rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ Hit, st.G.card := Finset.sum_le_sum fun v hv =>
          le_trans (Nat.mul_le_mul_right _ hS) (h.count v (hΩ.Hit_subset hv))
      _ = Hit.card * st.G.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Ω.C.wc Ω.m Ω.c * st.G.card := Nat.mul_le_mul_right _ hΩ.Hit_card

lemma card_Wpart_le (st : RState α) :
    (Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P).card ≤ ∑ u ∈ st.W, deg Ω.G0 Ω.P {u} := by
  classical
  refine le_trans (card_le_card (?_ :
    (Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P) ⊆
      st.W.biUnion fun u => Ω.G0.filter fun E => {u} ⊆ E \ Ω.P)) card_biUnion_le
  intro E hE
  rw [mem_filter] at hE
  obtain ⟨u, hu, hu'⟩ := hE.2
  exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hE.1, singleton_subset_iff.2 hu'⟩⟩

lemma card_Mpart_le (st : RState α) :
    (Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P).card ≤ ∑ T ∈ st.M, deg Ω.G0 Ω.P T := by
  classical
  refine le_trans (card_le_card (?_ :
    (Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P) ⊆
      st.M.biUnion fun T => Ω.G0.filter fun E => T ⊆ E \ Ω.P)) card_biUnion_le
  intro E hE
  rw [mem_filter] at hE
  obtain ⟨T, hT, hT'⟩ := hE.2
  exact mem_biUnion.2 ⟨T, hT, mem_filter.2 ⟨hE.1, hT'⟩⟩

lemma sum_chk_le {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) :
    ∑ T ∈ st.M, Ω.chk st T ≤ 2 ^ sz (addC Ω.c Ω.xnew) * st.G.card := by
  classical
  have hcomm : ∑ T ∈ st.M, Ω.chk st T
      = ∑ E ∈ st.G, (st.M.filter fun T => T ⊆ E \ Ω.P).card := by
    simp only [chk_def, deg, card_filter]
    exact Finset.sum_comm
  have hb : ∀ E ∈ st.G, (st.M.filter fun T => T ⊆ E \ Ω.P).card
      ≤ 2 ^ sz (addC Ω.c Ω.xnew) := by
    intro E hE
    refine le_trans (card_le_card fun T hT => mem_powerset.2 (mem_filter.1 hT).2) ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) (Ω.card_rem_le hΩ (h.G_sub hE))
  calc ∑ T ∈ st.M, Ω.chk st T
      = ∑ E ∈ st.G, (st.M.filter fun T => T ⊆ E \ Ω.P).card := hcomm
    _ ≤ ∑ _E ∈ st.G, 2 ^ sz (addC Ω.c Ω.xnew) := Finset.sum_le_sum hb
    _ = 2 ^ sz (addC Ω.c Ω.xnew) * st.G.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### The master inequality -/

/-- **The master inequality**: at the end of a round, the incoming family is bounded by the
outgoing family, up to the scale factor `wᵢ / b`, plus the negative answers times the first
degree ceiling. -/
theorem master {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) (hstop : Ω.Stop st) (hb : 1 ≤ Ω.b)
    (hbw : Ω.b ≤ Ω.C.wc Ω.m Ω.c) :
    (Ω.G0.card : ℝ) ≤ 2 ^ (sz (addC Ω.c Ω.xnew) + 2) * (Ω.C.wc Ω.m Ω.c / Ω.b) * st.G.card
      + st.W.card * Ω.Dold (addC Ω.c (∅, 0)) := by
  classical
  set k := sz (addC Ω.c Ω.xnew) with hk
  set w : ℝ := (Ω.C.wc Ω.m Ω.c : ℝ) / Ω.b with hw
  clear_value k w
  have hbpos : (0 : ℝ) < Ω.b := by exact_mod_cast hb
  have hwcpos : (0 : ℝ) < Ω.C.wc Ω.m Ω.c := lt_of_lt_of_le hbpos (by exact_mod_cast hbw)
  have hbne : (Ω.b : ℝ) ≠ 0 := ne_of_gt hbpos
  have hwcne : (Ω.C.wc Ω.m Ω.c : ℝ) ≠ 0 := ne_of_gt hwcpos
  have hwpos : (0 : ℝ) < w := by rw [hw]; exact div_pos hwcpos hbpos
  have hw1 : (1 : ℝ) ≤ w := by rw [hw]; exact (one_le_div hbpos).2 (by exact_mod_cast hbw)
  -- the four parts
  have hcov : Ω.G0 ⊆ st.A ∪ st.G ∪ (Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P) ∪
      (Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P) := by
    intro E hE
    rcases h.cover E hE with h1 | h1 | h1 | h1
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h1))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hE, h1⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hE, h1⟩)
  have hsplit : Ω.G0.card ≤ st.A.card + st.G.card +
      (Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P).card +
      (Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P).card := by
    refine le_trans (card_le_card hcov) (le_trans (card_union_le _ _) (Nat.add_le_add_right ?_ _))
    exact le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _)
  -- the active remainder
  have hA : (st.A.card : ℝ) ≤ w * st.G.card := by
    have := card_A_le hΩ h hstop
    rw [hw, div_mul_eq_mul_div, le_div_iff₀ hbpos, mul_comm]
    calc ((Ω.b : ℝ)) * st.A.card = ((Ω.b * st.A.card : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((Ω.C.wc Ω.m Ω.c * st.G.card : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Ω.C.wc Ω.m Ω.c : ℝ) * st.G.card := by push_cast; ring
  -- the negative answers
  have hW : ((Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P).card : ℝ)
      ≤ st.W.card * Ω.Dold (addC Ω.c (∅, 0)) := by
    have hcast : ((Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P).card : ℝ)
        ≤ ∑ u ∈ st.W, (deg Ω.G0 Ω.P {u} : ℝ) := by
      have h0 := card_Wpart_le (Ω := Ω) st
      have : ((Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P).card : ℝ)
          ≤ ((∑ u ∈ st.W, deg Ω.G0 Ω.P {u} : ℕ) : ℝ) := by exact_mod_cast h0
      simpa using this
    refine le_trans hcast ?_
    calc ∑ u ∈ st.W, (deg Ω.G0 Ω.P {u} : ℝ)
        ≤ ∑ _u ∈ st.W, Ω.Dold (addC Ω.c (∅, 0)) :=
          Finset.sum_le_sum fun u hu => Ω.deg_singleton_le hΩ (h.W_sub_cls hu)
      _ = st.W.card * Ω.Dold (addC Ω.c (∅, 0)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- the saturated test sets
  have hM : ((Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P).card : ℝ)
      ≤ 2 ^ (k + 1) * (w * st.G.card) := by
    have hcast : ((Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P).card : ℝ)
        ≤ ∑ T ∈ st.M, (deg Ω.G0 Ω.P T : ℝ) := by
      have h0 := card_Mpart_le (Ω := Ω) st
      have : ((Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P).card : ℝ)
          ≤ ((∑ T ∈ st.M, deg Ω.G0 Ω.P T : ℕ) : ℝ) := by exact_mod_cast h0
      simpa using this
    refine le_trans hcast ?_
    have hterm : ∀ T ∈ st.M, (deg Ω.G0 Ω.P T : ℝ) ≤ w * (2 * (Ω.chk st T : ℝ)) := by
      intro T hT
      obtain ⟨hTall, hTne, hTthin, hTprof⟩ := Ω.mem_cands.1 (h.M_sub hT)
      have h1 : (deg Ω.G0 Ω.P T : ℝ) ≤ Ω.Dold (Ω.C.pf T) :=
        hΩ.G0_deg T hTall hTthin hTne (hTprof.trans (le_addC Ω.c Ω.xnew))
      have h2 : Ω.Dold (Ω.C.pf T) ≤ w * Ω.Dnew (Ω.C.pf T) := by
        have h3 := hΩ.Dnew_scale (Ω.C.pf T)
        have h4 := mul_le_mul_of_nonneg_left h3 hwpos.le
        refine le_trans (le_of_eq ?_) h4
        rw [hw]
        field_simp
      have h3 : Ω.Dnew (Ω.C.pf T) ≤ 2 * (Ω.chk st T : ℝ) := h.M_big T hT
      have : w * Ω.Dnew (Ω.C.pf T) ≤ w * (2 * (Ω.chk st T : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 hwpos.le
      linarith
    calc ∑ T ∈ st.M, (deg Ω.G0 Ω.P T : ℝ)
        ≤ ∑ T ∈ st.M, w * (2 * (Ω.chk st T : ℝ)) := Finset.sum_le_sum hterm
      _ = w * (2 * ∑ T ∈ st.M, (Ω.chk st T : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ w * (2 * ((2 : ℝ) ^ k * st.G.card)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hwpos.le
          have h5 := sum_chk_le (Ω := Ω) hΩ h
          rw [← hk] at h5
          have hcast : (∑ T ∈ st.M, (Ω.chk st T : ℝ)) = ((∑ T ∈ st.M, Ω.chk st T : ℕ) : ℝ) := by
            push_cast; ring
          rw [hcast]
          exact_mod_cast h5
      _ = 2 ^ (k + 1) * (w * st.G.card) := by rw [pow_succ]; ring
  -- combine
  have hGnn : (0 : ℝ) ≤ (st.G.card : ℝ) := by positivity
  have hsplitR : (Ω.G0.card : ℝ) ≤ (st.A.card : ℝ) + (st.G.card : ℝ) +
      ((Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P).card : ℝ) +
      ((Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P).card : ℝ) := by exact_mod_cast hsplit
  have hone : (st.G.card : ℝ) ≤ w * st.G.card := le_mul_of_one_le_left hGnn hw1
  have hpow : (2 : ℝ) + 2 ^ (k + 1) ≤ 2 ^ (k + 2) := by
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have h3 : (2 : ℝ) ^ (k + 2) = 2 ^ k * 4 := by rw [pow_add]; norm_num
    rw [h2, h3]
    linarith
  have hwG : (0 : ℝ) ≤ w * st.G.card := mul_nonneg hwpos.le hGnn
  have hlast := mul_le_mul_of_nonneg_right hpow hwG
  calc (Ω.G0.card : ℝ)
      ≤ (st.A.card : ℝ) + (st.G.card : ℝ) +
        ((Ω.G0.filter fun E => ∃ u ∈ st.W, u ∈ E \ Ω.P).card : ℝ) +
        ((Ω.G0.filter fun E => ∃ T ∈ st.M, T ⊆ E \ Ω.P).card : ℝ) := hsplitR
    _ ≤ w * st.G.card + w * st.G.card +
        (st.W.card * Ω.Dold (addC Ω.c (∅, 0))) + 2 ^ (k + 1) * (w * st.G.card) :=
        add_le_add (add_le_add (add_le_add hA hone) hW) hM
    _ = (2 + 2 ^ (k + 1)) * (w * st.G.card) + st.W.card * Ω.Dold (addC Ω.c (∅, 0)) := by ring
    _ ≤ 2 ^ (k + 2) * (w * st.G.card) + st.W.card * Ω.Dold (addC Ω.c (∅, 0)) := by linarith
    _ = 2 ^ (k + 2) * w * st.G.card + st.W.card * Ω.Dold (addC Ω.c (∅, 0)) := by ring

/-! ### The output of a round -/

/-- After a round, the profile of the remainder of a linked edge has dropped in the coordinate
that the round lowered. -/
lemma pf_rem_le {st : RState α} (hΩ : Ω.Ok Hit) (h : Ω.Inv I st) {E : Finset α} (hE : E ∈ st.G) :
    Ω.C.pf (E \ (Ω.P ∪ st.S)) ≤ Ω.xnew := by
  obtain ⟨v, hv⟩ := h.G_meets E hE
  rw [mem_inter] at hv
  have hvcls : v ∈ Ω.C.cls Ω.c := h.S_sub_cls hv.2
  have hF : E \ (Ω.P ∪ st.S) ⊆ E \ Ω.P := sdiff_subset_sdiff subset_rfl subset_union_left
  have hprof : Ω.C.pf (E \ Ω.P) ≤ addC Ω.c Ω.xnew := hΩ.G0_prof E (h.G_sub hE)
  have hchain : Ω.C.pf (E \ (Ω.P ∪ st.S)) ≤ addC Ω.c Ω.xnew := (Ω.C.pf_mono hF).trans hprof
  cases hc : Ω.c with
  | some i =>
      rw [hc, Classes.cls_some] at hvcls
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj' : j ∈ (addC (some i) Ω.xnew).1 := by
          have := hchain.1 hj; rwa [hc] at this
        rw [addC_some, mem_insert] at hj'
        rcases hj' with rfl | hj'
        · exfalso
          obtain ⟨u, hu⟩ := Ω.C.mem_pf_fst.1 hj
          rw [mem_inter] at hu
          have huE : u ∈ E ∩ Ω.C.V j := mem_inter.2 ⟨(mem_sdiff.1 hu.1).1, hu.2⟩
          have hvE : v ∈ E ∩ Ω.C.V j := mem_inter.2 ⟨(mem_sdiff.1 hv.1).1, hvcls⟩
          have := hΩ.G0_thin E (h.G_sub hE) j
          have huv : u = v := card_le_one.1 this u huE v hvE
          exact (mem_sdiff.1 hu.1).2 (mem_union_right _ (huv ▸ hv.2))
        · exact hj'
      · have := hchain.2; rw [hc, addC_some] at this; exact this
  | none =>
      rw [hc, Classes.cls_none] at hvcls
      refine ⟨fun j hj => ?_, ?_⟩
      · have := hchain.1 hj; rwa [hc, addC_none] at this
      · have hsub : (E \ (Ω.P ∪ st.S)) ∩ Ω.C.Vl ⊆ ((E \ Ω.P) ∩ Ω.C.Vl).erase v := by
          intro x hx
          rw [mem_inter] at hx
          refine mem_erase.2 ⟨fun hxv => ?_, mem_inter.2 ⟨hF hx.1, hx.2⟩⟩
          exact (mem_sdiff.1 hx.1).2 (mem_union_right _ (hxv ▸ hv.2))
        have hvmem : v ∈ (E \ Ω.P) ∩ Ω.C.Vl := mem_inter.2 ⟨hv.1, hvcls⟩
        have h1 : ((E \ Ω.P) ∩ Ω.C.Vl).card ≤ Ω.xnew.2 + 1 := by
          have := hchain.2
          have h2 := hprof.2
          rw [hc, addC_none] at h2
          exact h2
        have h2 := card_le_card hsub
        rw [card_erase_of_mem hvmem] at h2
        have h3 : 1 ≤ ((E \ Ω.P) ∩ Ω.C.Vl).card := card_pos.2 ⟨v, hvmem⟩
        change ((E \ (Ω.P ∪ st.S)) ∩ Ω.C.Vl).card ≤ Ω.xnew.2
        omega

lemma inv_final (hΩ : Ω.Ok Hit) : Ω.Inv I (Ω.final I) := inv_run hΩ (Ω.inv_init hΩ) _

lemma stop_final (hΩ : Ω.Ok Hit) : Ω.Stop (Ω.final I) :=
  stop_run hΩ (Ω.inv_init hΩ) _ (le_of_eq (by rw [init_A]))

/-! ### Determinacy: the run is a function of the answers -/

lemma run_eq (Ω : Round α n) (I : Finset α) : ∀ (k : ℕ) (st : RState α),
    Ω.run I k st = Ω.interrogation.run I k st := by
  intro k
  induction k with
  | zero => intro st; rw [run, Interrogation.run_zero]
  | succ k ih =>
      intro st
      rw [run, Interrogation.run_succ]
      by_cases hs : Ω.Stop st
      · rw [if_pos hs, Interrogation.step_of_stop (Q := Ω.interrogation) (I := I) hs,
          Interrogation.run_of_stop (Q := Ω.interrogation) (I := I) hs]
      · have hstep : Ω.interrogation.step I st = Ω.step I st := by
          by_cases hI : Ω.pick st ⊆ I
          · rw [Interrogation.step_of_yes (Q := Ω.interrogation) hs hI, step_pos hI,
              interrogation_yes]
          · rw [Interrogation.step_of_no (Q := Ω.interrogation) hs hI, step_neg hI,
              interrogation_no]
        rw [if_neg hs, hstep, ih]

/-- The end state of a round is the end state of its interrogation. -/
lemma final_eq (Ω : Round α n) (I : Finset α) :
    Ω.final I = Ω.interrogation.run I Ω.G0.card Ω.init := Ω.run_eq I _ _

/-- **Determinacy**: two independent sets that both contain the answers recorded by their runs,
and record nothing beyond those answers, end the round in the same state. -/
lemma final_congr {Ω : Round α n} {I I' A : Finset α} (hAI : A ⊆ I) (hAI' : A ⊆ I')
    (hS : (Ω.final I).S ⊆ A) (hS' : (Ω.final I').S ⊆ A) : Ω.final I = Ω.final I' := by
  rw [final_eq] at hS
  rw [final_eq] at hS'
  rw [final_eq, final_eq]
  exact Interrogation.run_congr (Q := Ω.interrogation) hAI hAI' _ _ hS hS'

end Round

end AsymmetricContainers
