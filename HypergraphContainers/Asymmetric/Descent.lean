/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import Mathlib.Data.Finset.Sort
import HypergraphContainers.Asymmetric.Ceiling
import HypergraphContainers.Asymmetric.Round

/-!
# The ordered cover descent

This file iterates `AsymmetricContainers.Round` along a list of coordinates.  Each round lowers
one coordinate of the profile; the resulting family is retained as long as it keeps at least a
`β` fraction of the edges, and the descent stops at the first round where it does not.  At that
round the negative answers form a large set inside the queried class, and this is the shrink
produced by the container lemma.

## Main definitions

* `AsymmetricContainers.Descent` bundles the data of the descent.
* `Descent.descend` is the descent itself.
* `Descent.DInv` collects the invariants carried between rounds.
-/

open Finset

namespace AsymmetricContainers

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The order on coordinates in which the descent visits them: early classes in their own order,
and the last class after all of them. -/
def cle : Coord n → Coord n → Prop
  | some i, some j => i ≤ j
  | some _, none => True
  | none, some _ => False
  | none, none => True

lemma cle_refl (c : Coord n) : cle c c := by cases c <;> simp [cle]

lemma cle_trans {a b c : Coord n} : cle a b → cle b c → cle a c := by
  cases a <;> cases b <;> cases c <;> intro h1 h2 <;> first
    | exact trivial
    | exact h1.trans h2
    | exact h1.elim
    | exact h2.elim

/-- A list of coordinates that the descent may follow: no early coordinate is repeated, and the
last coordinate occurs only after all early ones. -/
def Proper : List (Coord n) → Prop
  | [] => True
  | some i :: L => i ∉ someSet L ∧ Proper L
  | none :: L => someSet L = ∅ ∧ Proper L

lemma Proper.tail {c : Coord n} {L : List (Coord n)} (h : Proper (c :: L)) : Proper L := by
  cases c
  · exact h.2
  · exact h.2

lemma sz_lev_cons {c : Coord n} {L : List (Coord n)} (h : Proper (c :: L)) :
    sz (lev (c :: L)) = sz (lev L) + 1 := by
  cases c with
  | some i => rw [lev_cons, sz_addC_of_notMem h.1]
  | none => rw [lev_cons, sz_addC_none]

lemma sz_mono {y z : Prof n} (h : y ≤ z) : sz y ≤ sz z :=
  Nat.add_le_add (card_le_card h.1) h.2

/-- The data of an ordered cover descent. -/
structure Descent (α : Type*) [DecidableEq α] (n : ℕ) where
  /-- The vertex classes. -/
  C : Classes α n
  /-- The independent set being described. -/
  I : Finset α
  /-- The fingerprint budget of a round. -/
  b : ℕ
  /-- The bound on the number of vertices of the last class outside `I`. -/
  m : ℕ
  /-- The parameter measuring the shrink in the last class. -/
  q : ℕ
  /-- The constant in the degree condition. -/
  R : ℝ
  /-- The family of edges, all of the same profile. -/
  Hz : Finset (Finset α)
  /-- That profile. -/
  z : Prof n

namespace Descent

variable (D : Descent α n)

/-- The scale attached to a coordinate. -/
def w : Coord n → ℕ := D.C.wc D.m

/-- The scale appearing in the conclusion. -/
def w' : Coord n → ℕ := D.C.wc' D.q

lemma w_def (c : Coord n) : D.w c = D.C.wc D.m c := rfl
lemma w'_def (c : Coord n) : D.w' c = D.C.wc' D.q c := rfl

/-- The product `m ^ y_r ∏_{i < r} |Vᵢ| ^ y_i` normalising the degree condition. -/
noncomputable def wt (y : Prof n) : ℝ := (D.m : ℝ) ^ y.2 * ∏ i ∈ y.1, ((D.C.V i).card : ℝ)

/-- The right-hand side of the degree condition. -/
noncomputable def Phi (y : Prof n) : ℝ :=
  D.R * D.Hz.card * (D.b : ℝ) ^ sz y / ((D.b : ℝ) * D.wt y) *
    (if 0 < y.2 then (D.m : ℝ) / D.q else 1)

/-- The right-hand side of the degree condition, with the factor `m / q` always present. -/
noncomputable def PhiP (y : Prof n) : ℝ :=
  D.R * D.Hz.card * (D.b : ℝ) ^ sz y / ((D.b : ℝ) * D.wt y) * ((D.m : ℝ) / D.q)

/-- The degree ceilings of the descent. -/
noncomputable def Dsq (L : List (Coord n)) : Prof n → ℝ := Dseq D.Phi D.b D.w L

/-- The total order `|x⁰|` of the profile being lowered. -/
def kk : ℕ := sz D.z

/-- The constant absorbing one round of the master inequality. -/
noncomputable def kap : ℝ := 2 ^ (D.kk + 2)

/-- The fraction of edges retained after the rounds of a list. -/
noncomputable def beta (D : Descent α n) : List (Coord n) → ℝ
  | [] => 1
  | c :: L => ((D.b : ℝ) / (2 * D.kap * D.w c)) * beta D L

@[simp] lemma beta_nil : D.beta [] = 1 := rfl

@[simp] lemma beta_cons (c : Coord n) (L : List (Coord n)) :
    D.beta (c :: L) = ((D.b : ℝ) / (2 * D.kap * D.w c)) * D.beta L := rfl

/-- The hypotheses of the descent. -/
structure Ok (D : Descent α n) : Prop where
  /-- The fingerprint budget is positive. -/
  hb : 1 ≤ D.b
  /-- The budget does not exceed the size of an early class. -/
  hbV : ∀ i, D.b ≤ (D.C.V i).card
  /-- The budget does not exceed `m`. -/
  hbm : D.b ≤ D.m
  /-- The parameter `q` is positive. -/
  hq : 1 ≤ D.q
  /-- The parameter `q` does not exceed `m`. -/
  hqm : D.q ≤ D.m
  /-- The constant of the degree condition is positive. -/
  hR : 0 < D.R
  /-- The family is nonempty. -/
  Hz_ne : D.Hz.Nonempty
  /-- Edges are sets of vertices. -/
  Hz_sub : ∀ E ∈ D.Hz, E ⊆ D.C.all
  /-- Edges meet each early class at most once. -/
  Hz_thin : ∀ E ∈ D.Hz, D.C.Thin E
  /-- All edges have profile `z`. -/
  Hz_prof : ∀ E ∈ D.Hz, D.C.pf E = D.z
  /-- `I` is independent. -/
  indep : ∀ E ∈ D.Hz, ¬ E ⊆ D.I
  /-- `I` misses at most `m` vertices of the last class. -/
  Im : (D.C.Vl \ D.I).card ≤ D.m
  /-- The degree condition. -/
  degb : ∀ T ⊆ D.C.all, D.C.Thin T → T.Nonempty → D.C.pf T ≤ D.z →
    (deg D.Hz ∅ T : ℝ) ≤ D.Phi (D.C.pf T)

/-! ### The degree bound along the path -/

variable {D}

lemma w_pos (hD : D.Ok) (c : Coord n) : 0 < D.w c := by
  cases c with
  | some i => exact lt_of_lt_of_le hD.hb (hD.hbV i)
  | none => exact lt_of_lt_of_le hD.hb hD.hbm

lemma w'_pos (hD : D.Ok) (c : Coord n) : 0 < D.w' c := by
  cases c with
  | some i => exact lt_of_lt_of_le hD.hb (hD.hbV i)
  | none => exact hD.hq

lemma wt_pos (hD : D.Ok) (y : Prof n) : 0 < D.wt y := by
  refine mul_pos (pow_pos ?_ _) (Finset.prod_pos fun i _ => ?_)
  · exact_mod_cast lt_of_lt_of_le hD.hb hD.hbm
  · exact_mod_cast lt_of_lt_of_le hD.hb (hD.hbV i)

lemma wt_addC (_hD : D.Ok) {c : Coord n} {y : Prof n} (hc : ∀ i, c = some i → i ∉ y.1) :
    D.wt (addC c y) = (D.w c : ℝ) * D.wt y := by
  cases c with
  | some i =>
      have hi : i ∉ y.1 := hc i rfl
      rw [addC_some, wt, wt, Finset.prod_insert hi]
      simp only [w, Classes.wc_some]
      ring
  | none =>
      rw [addC_none, wt, wt]
      simp only [w, Classes.wc_none]
      ring

lemma Phi_nonneg (hD : D.Ok) (y : Prof n) : 0 ≤ D.Phi y := by
  have h1 : (0 : ℝ) < D.b := by exact_mod_cast hD.hb
  have h2 := wt_pos hD y
  have h3 : (0 : ℝ) ≤ D.R * D.Hz.card * (D.b : ℝ) ^ sz y / ((D.b : ℝ) * D.wt y) :=
    div_nonneg (mul_nonneg (mul_nonneg hD.hR.le (by positivity)) (by positivity))
      (mul_nonneg (by positivity) h2.le)
  rw [Phi]
  split_ifs with h
  · have : (0 : ℝ) ≤ (D.m : ℝ) / D.q := by positivity
    positivity
  · linarith

lemma PhiP_nonneg (hD : D.Ok) (y : Prof n) : 0 ≤ D.PhiP y := by
  have h1 : (0 : ℝ) < D.b := by exact_mod_cast hD.hb
  have h2 := wt_pos hD y
  have h3 : (0 : ℝ) ≤ D.R * D.Hz.card * (D.b : ℝ) ^ sz y / ((D.b : ℝ) * D.wt y) :=
    div_nonneg (mul_nonneg (mul_nonneg hD.hR.le (by positivity)) (by positivity))
      (mul_nonneg (by positivity) h2.le)
  rw [PhiP]
  have : (0 : ℝ) ≤ (D.m : ℝ) / D.q := by positivity
  positivity

lemma Phi_le_PhiP (hD : D.Ok) (y : Prof n) : D.Phi y ≤ D.PhiP y := by
  have h1 : (0 : ℝ) < D.b := by exact_mod_cast hD.hb
  have h2 := wt_pos hD y
  have hq : (0 : ℝ) < D.q := by exact_mod_cast hD.hq
  have hmq : (1 : ℝ) ≤ (D.m : ℝ) / D.q :=
    (one_le_div hq).2 (by exact_mod_cast hD.hqm)
  have h3 : (0 : ℝ) ≤ D.R * D.Hz.card * (D.b : ℝ) ^ sz y / ((D.b : ℝ) * D.wt y) :=
    div_nonneg (mul_nonneg (mul_nonneg hD.hR.le (by positivity)) (by positivity))
      (mul_nonneg (by positivity) h2.le)
  rw [Phi, PhiP]
  split_ifs with h
  · exact le_rfl
  · nlinarith [h3, hmq]

lemma PhiP_addC (hD : D.Ok) {c : Coord n} {y : Prof n} (hc : ∀ i, c = some i → i ∉ y.1) :
    D.PhiP (addC c y) = ((D.b : ℝ) / D.w c) * D.PhiP y := by
  have hbne : (D.b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D.b := by exact_mod_cast hD.hb
    exact ne_of_gt this
  have hwne : (D.w c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D.w c := by exact_mod_cast w_pos hD c
    exact ne_of_gt this
  have hwtne : D.wt y ≠ 0 := ne_of_gt (wt_pos hD y)
  have hsz : sz (addC c y) = sz y + 1 := by
    cases c with
    | some i => exact sz_addC_of_notMem (hc i rfl)
    | none => exact sz_addC_none y
  rw [PhiP, PhiP, hsz, wt_addC hD hc, pow_succ]
  field_simp

lemma Phi_addC_some (hD : D.Ok) {i : Fin n} {y : Prof n} (hi : i ∉ y.1) :
    D.Phi (addC (some i) y) = ((D.b : ℝ) / D.w (some i)) * D.Phi y := by
  have hbne : (D.b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D.b := by exact_mod_cast hD.hb
    exact ne_of_gt this
  have hwne : (D.w (some i) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D.w (some i) := by exact_mod_cast w_pos hD (some i)
    exact ne_of_gt this
  have hwtne : D.wt y ≠ 0 := ne_of_gt (wt_pos hD y)
  have hsz : sz (addC (some i) y) = sz y + 1 := sz_addC_of_notMem hi
  have hind : (addC (some i) y).2 = y.2 := rfl
  rw [Phi, Phi, hsz, wt_addC hD (by rintro j ⟨rfl⟩; exact hi), pow_succ, hind]
  split_ifs <;> field_simp

variable (D)

lemma kap_pos : 0 < D.kap := by rw [kap]; positivity

lemma prodW_eq_beta (L : List (Coord n)) :
    prodW D.b D.w L = (2 * D.kap) ^ L.length * D.beta L := by
  have hk : D.kap ≠ 0 := ne_of_gt D.kap_pos
  induction L with
  | nil => simp
  | cons c L ih =>
      rw [prodW_cons, ih, beta_cons, List.length_cons, pow_succ]
      field_simp

variable {D}

lemma Dsq_nonneg (hD : D.Ok) (L : List (Coord n)) (y : Prof n) : 0 ≤ D.Dsq L y :=
  Dseq_nonneg hD.hb (w_pos hD) (Phi_nonneg hD) L y

lemma Phi_single_some (hD : D.Ok) (i : Fin n) :
    D.Phi (addC (some i) (∅, 0)) = D.R * D.Hz.card / D.w' (some i) := by
  have hbne : (D.b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D.b := by exact_mod_cast hD.hb
    exact ne_of_gt this
  have hVne : ((D.C.V i).card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (D.C.V i).card := by exact_mod_cast lt_of_lt_of_le hD.hb (hD.hbV i)
    exact ne_of_gt this
  have hsz : sz (addC (some i) (∅, 0) : Prof n) = 1 := by simp [sz, addC]
  have hwt : D.wt (addC (some i) (∅, 0)) = ((D.C.V i).card : ℝ) := by
    simp [wt, addC]
  rw [Phi, hsz, hwt]
  simp only [addC_some, w', Classes.wc'_some]
  norm_num
  field_simp

lemma PhiP_single_none (hD : D.Ok) :
    D.PhiP (addC none (∅, 0) : Prof n) = D.R * D.Hz.card / D.w' none := by
  have hbne : (D.b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D.b := by exact_mod_cast hD.hb
    exact ne_of_gt this
  have hmne : (D.m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D.m := by exact_mod_cast lt_of_lt_of_le hD.hb hD.hbm
    exact ne_of_gt this
  have hqne : (D.q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D.q := by exact_mod_cast hD.hq
    exact ne_of_gt this
  have hsz : sz (addC none (∅, 0) : Prof n) = 1 := by simp [sz, addC]
  have hwt : D.wt (addC none (∅, 0) : Prof n) = (D.m : ℝ) := by simp [wt, addC]
  rw [PhiP, hsz, hwt]
  simp only [w', Classes.wc'_none]
  field_simp

/-- The first degree ceiling at the currently lowered coordinate. -/
lemma Dsq_single_le (hD : D.Ok) {c : Coord n} {L : List (Coord n)}
    (hcompat : Compat L (addC c (∅, 0))) (hall : ∀ i, c = some i → ∀ c' ∈ L, c' ≠ none) :
    D.Dsq L (addC c (∅, 0)) ≤ 2 ^ L.length * prodW D.b D.w L * (D.R * D.Hz.card / D.w' c) := by
  cases hc : c with
  | some i =>
      subst hc
      have hstep : ∀ (c' : Coord n) (y : Prof n), c' ≠ none → (∀ j, c' = some j → j ∉ y.1) →
          D.Phi (addC c' y) = ((D.b : ℝ) / D.w c') * D.Phi y := by
        rintro (_ | j) y hne hfresh
        · exact absurd rfl hne
        · exact Phi_addC_some hD (hfresh j rfl)
      have := Dseq_le (Φ := D.Phi) (b := D.b) (w := D.w) (P := D.Phi)
        (Allowed := fun c' => c' ≠ none) hD.hb (w_pos hD) (Phi_nonneg hD) hstep
        (fun y => le_rfl) L (addC (some i) (∅, 0)) hcompat (hall i rfl)
      rwa [Phi_single_some hD i] at this
  | none =>
      subst hc
      have hstep : ∀ (c' : Coord n) (y : Prof n), True → (∀ j, c' = some j → j ∉ y.1) →
          D.PhiP (addC c' y) = ((D.b : ℝ) / D.w c') * D.PhiP y := by
        intro c' y _ hfresh
        exact PhiP_addC hD hfresh
      have := Dseq_le (Φ := D.Phi) (b := D.b) (w := D.w) (P := D.PhiP)
        (Allowed := fun _ => True) hD.hb (w_pos hD) (PhiP_nonneg hD) hstep
        (Phi_le_PhiP hD) L (addC none (∅, 0)) hcompat (fun _ _ => trivial)
      rwa [PhiP_single_none hD] at this

/-! ### The descent -/

variable (D)

/-- The set that every remainder is required to meet at a round: the queried class for an early
coordinate, and the part of the last class outside `I` for the last coordinate. -/
def hitOf : Coord n → Finset α
  | some i => D.C.V i
  | none => D.C.Vl \ D.I

@[simp] lemma hitOf_some (i : Fin n) : D.hitOf (some i) = D.C.V i := rfl
@[simp] lemma hitOf_none : D.hitOf none = D.C.Vl \ D.I := rfl

/-- The round performed at one step of the descent. -/
noncomputable def mkRound (c : Coord n) (consumed rest : List (Coord n)) (P : Finset α)
    (𝓖 : Finset (Finset α)) : Round α n where
  C := D.C
  c := c
  P := P
  I := D.I
  b := D.b
  m := D.m
  xnew := lev rest
  Dold := D.Dsq consumed
  Dnew := D.Dsq (c :: consumed)
  G0 := 𝓖
  Hit := D.hitOf c

section
variable (c : Coord n) (consumed rest : List (Coord n)) (P : Finset α) (𝓖 : Finset (Finset α))

@[simp] lemma mkRound_C : (D.mkRound c consumed rest P 𝓖).C = D.C := rfl
@[simp] lemma mkRound_c : (D.mkRound c consumed rest P 𝓖).c = c := rfl
@[simp] lemma mkRound_P : (D.mkRound c consumed rest P 𝓖).P = P := rfl
@[simp] lemma mkRound_I : (D.mkRound c consumed rest P 𝓖).I = D.I := rfl
@[simp] lemma mkRound_b : (D.mkRound c consumed rest P 𝓖).b = D.b := rfl
@[simp] lemma mkRound_m : (D.mkRound c consumed rest P 𝓖).m = D.m := rfl
@[simp] lemma mkRound_xnew : (D.mkRound c consumed rest P 𝓖).xnew = lev rest := rfl
@[simp] lemma mkRound_Dold : (D.mkRound c consumed rest P 𝓖).Dold = D.Dsq consumed := rfl
@[simp] lemma mkRound_Dnew : (D.mkRound c consumed rest P 𝓖).Dnew = D.Dsq (c :: consumed) := rfl
@[simp] lemma mkRound_G0 : (D.mkRound c consumed rest P 𝓖).G0 = 𝓖 := rfl
@[simp] lemma mkRound_Hit : (D.mkRound c consumed rest P 𝓖).Hit = D.hitOf c := rfl

end

open scoped Classical in
/-- The descent: run rounds along `rest`, retaining the outcome as long as it keeps a `β`
fraction of the edges, and stopping at the first round where it does not.  It returns the
accumulated fingerprint, the coordinate at which it stopped, and the negative answers there. -/
noncomputable def descend :
    List (Coord n) → List (Coord n) → Finset α → Finset (Finset α) →
      Finset α × Coord n × Finset α
  | _, [], P, _ => (P, none, ∅)
  | consumed, c :: rest, P, 𝓖 =>
      if D.beta (c :: consumed) * D.Hz.card ≤
          (((D.mkRound c consumed rest P 𝓖).final).G.card : ℝ) then
        descend (c :: consumed) rest (P ∪ ((D.mkRound c consumed rest P 𝓖).final).S)
          ((D.mkRound c consumed rest P 𝓖).final).G
      else (P ∪ ((D.mkRound c consumed rest P 𝓖).final).S, c,
        ((D.mkRound c consumed rest P 𝓖).final).W)

/-- The invariants carried from round to round. -/
structure DInv (consumed restFull : List (Coord n)) (P : Finset α)
    (𝓖 : Finset (Finset α)) : Prop where
  /-- The consumed coordinates are distinct and disjoint from the remaining ones. -/
  compat : Compat consumed (lev restFull)
  /-- The remaining coordinates form an admissible path. -/
  proper : Proper restFull
  /-- The remaining coordinates are increasing. -/
  sorted : List.Pairwise cle restFull
  /-- Once the last coordinate has been queried, no early one remains. -/
  nones : ∀ c' ∈ consumed, c' = none → someSet restFull = ∅
  /-- The consumed list is not longer than the whole path. -/
  len : consumed.length + sz (lev restFull) ≤ D.kk
  /-- The current family consists of edges of `Hz`. -/
  Gsub : 𝓖 ⊆ D.Hz
  /-- Remainders have profile at most the current level. -/
  prof : ∀ E ∈ 𝓖, D.C.pf (E \ P) ≤ lev restFull
  /-- Degrees are below the current ceilings. -/
  degb : ∀ T ⊆ D.C.all, D.C.Thin T → T.Nonempty → D.C.pf T ≤ lev restFull →
    (deg 𝓖 P T : ℝ) ≤ D.Dsq consumed (D.C.pf T)
  /-- A `β` fraction of the edges has been retained. -/
  big : D.beta consumed * D.Hz.card ≤ (𝓖.card : ℝ)
  /-- The fingerprint lies in `I`. -/
  PI : P ⊆ D.I
  /-- Classes not yet queried carry no fingerprint. -/
  fresh : ∀ i ∈ (lev restFull).1, P ∩ D.C.V i = ∅
  /-- Each early class carries at most `b` fingerprint vertices. -/
  PV : ∀ i, (P ∩ D.C.V i).card ≤ D.b
  /-- The last class carries at most `b` fingerprint vertices per remaining round. -/
  Pl : (P ∩ D.C.Vl).card + D.b * (lev restFull).2 ≤ D.b * D.z.2
  /-- The current level is below `z`. -/
  levle : lev restFull ≤ D.z
  /-- The classes already queried precede the remaining ones. -/
  Ple : ∀ i, (P ∩ D.C.V i).Nonempty → ∀ c' ∈ restFull, cle (some i) c'
  /-- If the last class has been queried, only it remains. -/
  Ple2 : (P ∩ D.C.Vl).Nonempty → ∀ c' ∈ restFull, cle none c'

variable {D}

lemma mkRound_ok (hD : D.Ok) {c : Coord n} {consumed rest : List (Coord n)} {P : Finset α}
    {𝓖 : Finset (Finset α)} (hinv : D.DInv consumed (c :: rest) P 𝓖) :
    (D.mkRound c consumed rest P 𝓖).Ok := by
  constructor
  case c_notMem =>
      simp only [mkRound_c, mkRound_xnew]
      rintro i rfl
      exact hinv.proper.1
  case Dold_nonneg =>
      simp only [mkRound_Dold]
      exact fun y => Dsq_nonneg hD consumed y
  case Dnew_lower =>
      simp only [mkRound_Dold, mkRound_Dnew, mkRound_c]
      exact fun y => le_max_left _ _
  case Dnew_scale =>
      simp only [mkRound_Dold, mkRound_Dnew, mkRound_c, mkRound_b, mkRound_C, mkRound_m]
      exact fun y => le_max_right _ _
  case G0_subset =>
      simp only [mkRound_G0, mkRound_C]
      exact fun E hE => hD.Hz_sub E (hinv.Gsub hE)
  case G0_thin =>
      simp only [mkRound_G0, mkRound_C]
      exact fun E hE => hD.Hz_thin E (hinv.Gsub hE)
  case G0_prof =>
      simp only [mkRound_G0, mkRound_C, mkRound_P, mkRound_c, mkRound_xnew]
      intro E hE
      have := hinv.prof E hE
      rwa [lev_cons] at this
  case Hit_subset =>
      simp only [mkRound_Hit, mkRound_C, mkRound_c]
      cases c with
      | some i => exact subset_rfl
      | none => exact sdiff_subset
  case Hit_card =>
      simp only [mkRound_Hit, mkRound_C, mkRound_c, mkRound_m]
      cases c with
      | some i => exact le_rfl
      | none => exact hD.Im
  case G0_meets =>
      simp only [mkRound_G0, mkRound_P, mkRound_Hit]
      intro E hE
      cases c with
      | some i =>
          have hi : i ∈ (lev (some i :: rest) : Prof n).1 := by
            rw [lev_cons, addC_some]; exact mem_insert_self _ _
          have hiz : i ∈ D.z.1 := hinv.levle.1 hi
          have hpf : D.C.pf E = D.z := hD.Hz_prof E (hinv.Gsub hE)
          obtain ⟨v, hv⟩ := D.C.mem_pf_fst.1 (show i ∈ (D.C.pf E).1 by rw [hpf]; exact hiz)
          rw [mem_inter] at hv
          have hPi : P ∩ D.C.V i = ∅ := hinv.fresh i hi
          refine ⟨v, mem_inter.2 ⟨mem_sdiff.2 ⟨hv.1, fun hcon => ?_⟩, ?_⟩⟩
          · have hmem : v ∈ P ∩ D.C.V i := mem_inter.2 ⟨hcon, hv.2⟩
            rw [hPi] at hmem
            exact absurd hmem (notMem_empty v)
          · rw [hitOf_some]; exact hv.2
      | none =>
          have hempty : someSet (rest : List (Coord n)) = ∅ := hinv.proper.1
          have hlev1 : (lev (none :: rest) : Prof n).1 = ∅ := by
            rw [lev_cons, addC_none]; exact hempty
          have hprof := hinv.prof E hE
          have h1 : (D.C.pf (E \ P)).1 ⊆ (∅ : Finset (Fin n)) := hlev1 ▸ hprof.1
          have hsubVl : E \ P ⊆ D.C.Vl := by
            intro v hv
            have hvall : v ∈ D.C.all := hD.Hz_sub E (hinv.Gsub hE) (mem_sdiff.1 hv).1
            rw [Classes.all, mem_union] at hvall
            rcases hvall with h | h
            · exfalso
              obtain ⟨i, _, hi⟩ := mem_biUnion.1 h
              have hmem : i ∈ (D.C.pf (E \ P)).1 := D.C.mem_pf_fst.2 ⟨v, mem_inter.2 ⟨hv, hi⟩⟩
              exact absurd (h1 hmem) (notMem_empty i)
            · exact h
          have hnotsub : ¬ (E \ P) ⊆ D.I := by
            intro hcon
            refine hD.indep E (hinv.Gsub hE) fun v hv => ?_
            by_cases hvP : v ∈ P
            · exact hinv.PI hvP
            · exact hcon (mem_sdiff.2 ⟨hv, hvP⟩)
          obtain ⟨v, hv, hvI⟩ := not_subset.1 hnotsub
          refine ⟨v, mem_inter.2 ⟨hv, ?_⟩⟩
          rw [hitOf_none]
          exact mem_sdiff.2 ⟨hsubVl hv, hvI⟩
  case G0_deg =>
      simp only [mkRound_G0, mkRound_C, mkRound_P, mkRound_c, mkRound_xnew, mkRound_Dold]
      intro T hT hthin hne hprof
      rw [← lev_cons] at hprof
      exact hinv.degb T hT hthin hne hprof

/-! ### The fingerprint bookkeeping -/

lemma inter_cls_eq_empty {c : Coord n} {S : Finset α} (hS : S ⊆ D.C.cls c) {i : Fin n}
    (hne : c ≠ some i) : S ∩ D.C.V i = ∅ := by
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  rw [mem_inter] at hv
  cases c with
  | some j =>
      have hji : j ≠ i := fun h => hne (by rw [h])
      exact D.C.notMem_V_of_mem_V (hS hv.1) (Ne.symm hji) hv.2
  | none => exact D.C.notMem_V_of_mem_Vl (hS hv.1) hv.2

lemma inter_Vl_eq_empty {i : Fin n} {S : Finset α} (hS : S ⊆ D.C.V i) : S ∩ D.C.Vl = ∅ := by
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  rw [mem_inter] at hv
  exact D.C.notMem_Vl_of_mem_V (hS hv.1) hv.2

lemma fingerprint_step (_hD : D.Ok) {c : Coord n} {consumed rest : List (Coord n)}
    {P S : Finset α}
    {𝓖 : Finset (Finset α)} (hinv : D.DInv consumed (c :: rest) P 𝓖)
    (hSI : S ⊆ D.I) (hScls : S ⊆ D.C.cls c) (hScard : S.card ≤ D.b) :
    (P ∪ S ⊆ D.I) ∧ (∀ i, ((P ∪ S) ∩ D.C.V i).card ≤ D.b) ∧
      ((P ∪ S) ∩ D.C.Vl).card + D.b * (lev rest).2 ≤ D.b * D.z.2 ∧
      (∀ i ∈ (lev rest).1, (P ∪ S) ∩ D.C.V i = ∅) ∧
      (∀ i, ((P ∪ S) ∩ D.C.V i).Nonempty → cle (some i) c) ∧
      (((P ∪ S) ∩ D.C.Vl).Nonempty → cle none c) := by
  have hdistr : ∀ X : Finset α, (P ∪ S) ∩ X = (P ∩ X) ∪ (S ∩ X) := fun X => by
    rw [Finset.union_inter_distrib_right]
  have hlevsub : (lev rest).1 ⊆ (lev (c :: rest)).1 := by
    rw [lev_cons]; exact (le_addC c (lev rest)).1
  refine ⟨union_subset hinv.PI hSI, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hci : c = some i
    · subst hci
      have hi : i ∈ (lev (some i :: rest) : Prof n).1 := by
        rw [lev_cons, addC_some]; exact mem_insert_self _ _
      rw [hdistr, hinv.fresh i hi, empty_union]
      exact le_trans (card_le_card inter_subset_left) hScard
    · rw [hdistr, D.inter_cls_eq_empty hScls hci, union_empty]
      exact hinv.PV i
  · cases c with
    | some i =>
        have hSl : S ∩ D.C.Vl = ∅ := D.inter_Vl_eq_empty hScls
        rw [hdistr, hSl, union_empty]
        have h2 : (lev (some i :: rest) : Prof n).2 = (lev rest).2 := rfl
        have := hinv.Pl
        rw [h2] at this
        exact this
    | none =>
        have hcard : ((P ∪ S) ∩ D.C.Vl).card ≤ (P ∩ D.C.Vl).card + D.b := by
          rw [hdistr]
          refine le_trans (card_union_le _ _) (Nat.add_le_add_left ?_ _)
          exact le_trans (card_le_card inter_subset_left) hScard
        have h2 : (lev (none :: rest) : Prof n).2 = (lev rest).2 + 1 := rfl
        have hPl := hinv.Pl
        rw [h2] at hPl
        calc ((P ∪ S) ∩ D.C.Vl).card + D.b * (lev rest).2
            ≤ ((P ∩ D.C.Vl).card + D.b) + D.b * (lev rest).2 :=
              Nat.add_le_add_right hcard _
          _ = (P ∩ D.C.Vl).card + D.b * ((lev rest).2 + 1) := by ring
          _ ≤ D.b * D.z.2 := hPl
  · intro i hi
    have hci : c ≠ some i := by
      rintro rfl
      exact hinv.proper.1 hi
    rw [hdistr, hinv.fresh i (hlevsub hi), D.inter_cls_eq_empty hScls hci, union_empty]
  · intro i hi
    rw [hdistr] at hi
    rcases hi with ⟨v, hv⟩
    rw [mem_union] at hv
    rcases hv with hv | hv
    · exact hinv.Ple i ⟨v, hv⟩ c (List.mem_cons_self ..)
    · rw [mem_inter] at hv
      cases c with
      | some j =>
          have : j = i := by
            by_contra hne
            exact D.C.notMem_V_of_mem_V (hScls hv.1) (Ne.symm hne) hv.2
          subst this
          exact cle_refl _
      | none => exact absurd hv.2 (D.C.notMem_V_of_mem_Vl (hScls hv.1))
  · intro hi
    rw [hdistr] at hi
    rcases hi with ⟨v, hv⟩
    rw [mem_union] at hv
    rcases hv with hv | hv
    · exact hinv.Ple2 ⟨v, hv⟩ c (List.mem_cons_self ..)
    · rw [mem_inter] at hv
      cases c with
      | some j => exact absurd (hScls hv.1) (D.C.notMem_V_of_mem_Vl hv.2)
      | none => exact cle_refl _

lemma beta_pos (hD : D.Ok) (L : List (Coord n)) : 0 < D.beta L := by
  induction L with
  | nil => norm_num
  | cons c L ih =>
      refine mul_pos (div_pos (by exact_mod_cast hD.hb) ?_) ih
      have h1 : (0 : ℝ) < D.kap := D.kap_pos
      have h2 : (0 : ℝ) < D.w c := by exact_mod_cast w_pos hD c
      positivity

lemma one_le_four_kap : (1 : ℝ) ≤ 4 * D.kap := by
  have h1 : (1 : ℝ) ≤ D.kap := by
    rw [kap]
    exact one_le_pow₀ (by norm_num)
  linarith

/-! ### The conclusion of the descent -/

/-- What the descent produces: an enlarged fingerprint, a coordinate, and a large set of vertices
outside `I` in that coordinate's class. -/
structure DOut (D : Descent α n) (P : Finset α) (out : Finset α × Coord n × Finset α) : Prop where
  /-- The fingerprint has only grown. -/
  sub : P ⊆ out.1
  /-- The fingerprint lies in `I`. -/
  PI : out.1 ⊆ D.I
  /-- Each early class carries at most `b` fingerprint vertices. -/
  PV : ∀ i, (out.1 ∩ D.C.V i).card ≤ D.b
  /-- The last class carries at most `b * z_r` fingerprint vertices. -/
  Pl : (out.1 ∩ D.C.Vl).card ≤ D.b * D.z.2
  /-- The negative answers lie in the stopped class. -/
  Wsub : out.2.2 ⊆ D.C.cls out.2.1
  /-- The negative answers lie outside `I`. -/
  WI : Disjoint out.2.2 D.I
  /-- Only classes at most the stopped one carry fingerprint vertices. -/
  Ple : ∀ i, (out.1 ∩ D.C.V i).Nonempty → cle (some i) out.2.1
  /-- A fingerprint vertex in the last class forces the descent to stop there. -/
  Ple2 : (out.1 ∩ D.C.Vl).Nonempty → cle none out.2.1
  /-- The negative answers are numerous. -/
  shrink : (D.w' out.2.1 : ℝ) ≤ 2 * (4 * D.kap) ^ D.kk * D.R * out.2.2.card

/-- **The ordered cover descent**: the descent stops at some coordinate with a large set of
vertices of that class outside `I`. -/
theorem descend_spec (hD : D.Ok) : ∀ (restFull consumed : List (Coord n)) (P : Finset α)
    (𝓖 : Finset (Finset α)), D.DInv consumed restFull P 𝓖 →
    D.DOut P (D.descend consumed restFull P 𝓖) := by
  intro restFull
  induction restFull with
  | nil =>
      intro consumed P 𝓖 hinv
      exfalso
      have hβ : 0 < D.beta consumed := beta_pos hD consumed
      have hH : (0 : ℝ) < D.Hz.card := by
        exact_mod_cast card_pos.2 hD.Hz_ne
      have hGpos : (0 : ℝ) < 𝓖.card := lt_of_lt_of_le (by positivity) hinv.big
      obtain ⟨E, hE⟩ := card_pos.1 (by exact_mod_cast hGpos)
      have hprof := hinv.prof E hE
      have hEP : E \ P = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv
        have hvall : v ∈ D.C.all := hD.Hz_sub E (hinv.Gsub hE) (mem_sdiff.1 hv).1
        rw [Classes.all, mem_union] at hvall
        rcases hvall with h | h
        · obtain ⟨i, _, hi⟩ := mem_biUnion.1 h
          have hmem : i ∈ (D.C.pf (E \ P)).1 := D.C.mem_pf_fst.2 ⟨v, mem_inter.2 ⟨hv, hi⟩⟩
          exact absurd (hprof.1 hmem) (by simp [lev, someSet])
        · have h2 : 0 < ((E \ P) ∩ D.C.Vl).card := card_pos.2 ⟨v, mem_inter.2 ⟨hv, h⟩⟩
          have h3 := hprof.2
          simp only [lev, Classes.pf_snd, noneCount] at h3
          omega
      refine hD.indep E (hinv.Gsub hE) fun v hv => ?_
      by_cases hvP : v ∈ P
      · exact hinv.PI hvP
      · exact absurd (mem_sdiff.2 ⟨hv, hvP⟩) (by rw [hEP]; exact notMem_empty v)
  | cons c rest ih =>
      intro consumed P 𝓖 hinv
      have hΩ : (D.mkRound c consumed rest P 𝓖).Ok := mkRound_ok hD hinv
      set Ω := D.mkRound c consumed rest P 𝓖 with hΩdef
      set st := Ω.final with hstdef
      have hInvSt : Ω.Inv st := Ω.inv_final hΩ
      have hStop : Ω.Stop st := Ω.stop_final hΩ
      have hSI : st.S ⊆ D.I := hInvSt.S_sub_I
      have hScls : st.S ⊆ D.C.cls c := hInvSt.S_sub_cls
      have hScard : st.S.card ≤ D.b := hInvSt.S_card
      obtain ⟨hPI', hPV', hPl', hfresh', hPle', hPle2'⟩ :=
        fingerprint_step hD hinv hSI hScls hScard
      have hpairs := List.pairwise_cons.1 hinv.sorted
      have hszcons : sz (lev (c :: rest)) = sz (lev rest) + 1 := sz_lev_cons hinv.proper
      have hlevle' : lev rest ≤ D.z := le_trans (by rw [lev_cons]; exact le_addC c (lev rest))
        hinv.levle
      have hsomeSub : someSet rest ⊆ someSet (c :: rest) := by
        cases c with
        | some i => exact subset_insert _ _
        | none => exact subset_rfl
      rw [descend]
      split_ifs with hret
      · -- the outcome is retained: recurse
        have hinv' : D.DInv (c :: consumed) rest (P ∪ st.S) st.G := by
          have hnotmem : ∀ i, c = some i → i ∉ someSet consumed := by
            rintro i rfl
            have hi : i ∈ (lev (some i :: rest) : Prof n).1 := by
              rw [lev_cons, addC_some]; exact mem_insert_self _ _
            exact fun hcon => (Finset.disjoint_left.1 hinv.compat.2 hcon) hi
          refine ⟨?_, hinv.proper.tail, hpairs.2, ?_, ?_, ?_, ?_, ?_, hret, hPI', hfresh',
            hPV', hPl', hlevle', ?_, ?_⟩
          · refine ⟨?_, ?_⟩
            · cases c with
              | some i => exact ⟨hnotmem i rfl, hinv.compat.1⟩
              | none => exact hinv.compat.1
            · have hdisj : Disjoint (someSet consumed) (someSet rest) :=
                hinv.compat.2.mono_right hsomeSub
              cases c with
              | some i =>
                  refine Finset.disjoint_insert_left.2 ⟨hinv.proper.1, hdisj⟩
              | none => exact hdisj
          · intro c' hc' hnone
            rcases List.mem_cons.1 hc' with rfl | hc'
            · subst hnone
              exact hinv.proper.1
            · refine Finset.subset_empty.1 ?_
              rw [← hinv.nones c' hc' hnone]
              exact hsomeSub
          · have := hinv.len
            rw [hszcons] at this
            simp only [List.length_cons]
            omega
          · exact fun E hE => hinv.Gsub (hInvSt.G_sub hE)
          · intro E hE
            exact Ω.pf_rem_le hΩ hInvSt hE
          · intro T hT hthin hne hprof
            have hmem : T ∈ Ω.cands := Ω.mem_cands.2 ⟨hT, hne, hthin, hprof⟩
            exact hInvSt.degInv T hmem
          · intro i hi c' hc'
            exact cle_trans (hPle' i hi) (hpairs.1 c' hc')
          · intro hi c' hc'
            exact cle_trans (hPle2' hi) (hpairs.1 c' hc')
        have hout := ih (c :: consumed) (P ∪ st.S) st.G hinv'
        exact ⟨subset_union_left.trans hout.sub, hout.PI, hout.PV, hout.Pl, hout.Wsub,
          hout.WI, hout.Ple, hout.Ple2, hout.shrink⟩
      · -- the outcome is discarded: stop here
        refine ⟨subset_union_left, hPI', hPV', ?_, hInvSt.W_sub_cls, hInvSt.W_disj_I,
          hPle', hPle2', ?_⟩
        · exact le_trans (Nat.le_add_right _ _) hPl'
        · -- the shrink
          have hbw : Ω.b ≤ Ω.C.wc Ω.m Ω.c := by
            simp only [hΩdef, mkRound_b, mkRound_C, mkRound_m, mkRound_c]
            cases c with
            | some i => exact hD.hbV i
            | none => exact hD.hbm
          have hmaster := Round.master hΩ hInvSt hStop hD.hb hbw
          simp only [hΩdef, mkRound_G0, mkRound_c, mkRound_xnew, mkRound_C, mkRound_m,
            mkRound_b, mkRound_Dold, ← D.w_def] at hmaster
          set K : ℝ := (4 * D.kap) ^ D.kk with hK
          have hbpos : (0 : ℝ) < D.b := by exact_mod_cast hD.hb
          have hwpos : (0 : ℝ) < D.w c := by exact_mod_cast w_pos hD c
          have hw'pos : (0 : ℝ) < D.w' c := by exact_mod_cast w'_pos hD c
          have hkappos : (0 : ℝ) < D.kap := D.kap_pos
          have hβ : 0 < D.beta consumed := beta_pos hD consumed
          have hH : (0 : ℝ) < D.Hz.card := by exact_mod_cast card_pos.2 hD.Hz_ne
          have hGnn : (0 : ℝ) ≤ st.G.card := by positivity
          have hWnn : (0 : ℝ) ≤ st.W.card := by positivity
          have hstA : (2 : ℝ) ^ (sz (addC c (lev rest)) + 2) ≤ D.kap := by
            rw [kap]
            refine pow_le_pow_right₀ (by norm_num) ?_
            have h1 : sz (lev (c :: rest)) ≤ D.kk := by rw [kk]; exact sz_mono hinv.levle
            rw [lev_cons] at h1
            omega
          have hSG : (st.G.card : ℝ) ≤ ((D.b : ℝ) / (2 * D.kap * D.w c)) * 𝓖.card := by
            calc (st.G.card : ℝ)
                ≤ D.beta (c :: consumed) * D.Hz.card := le_of_lt (lt_of_not_ge hret)
              _ = ((D.b : ℝ) / (2 * D.kap * D.w c)) * (D.beta consumed * D.Hz.card) := by
                  rw [D.beta_cons]; ring
              _ ≤ ((D.b : ℝ) / (2 * D.kap * D.w c)) * 𝓖.card :=
                  mul_le_mul_of_nonneg_left hinv.big (by positivity)
          have hkey : D.kap * ((D.w c : ℝ) / D.b) * ((D.b : ℝ) / (2 * D.kap * D.w c)) = 1 / 2 := by
            field_simp
          have hterm1 : (2 : ℝ) ^ (sz (addC c (lev rest)) + 2) * ((D.w c : ℝ) / D.b) * st.G.card
              ≤ (𝓖.card : ℝ) / 2 := by
            calc (2 : ℝ) ^ (sz (addC c (lev rest)) + 2) * ((D.w c : ℝ) / D.b) * st.G.card
                ≤ D.kap * ((D.w c : ℝ) / D.b) * st.G.card :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hstA (by positivity)) hGnn
              _ ≤ D.kap * ((D.w c : ℝ) / D.b) * (((D.b : ℝ) / (2 * D.kap * D.w c)) * 𝓖.card) :=
                  mul_le_mul_of_nonneg_left hSG (by positivity)
              _ = (D.kap * ((D.w c : ℝ) / D.b) * ((D.b : ℝ) / (2 * D.kap * D.w c))) * 𝓖.card := by
                  ring
              _ = (𝓖.card : ℝ) / 2 := by rw [hkey]; ring
          have hWD : (𝓖.card : ℝ) / 2 ≤ st.W.card * D.Dsq consumed (addC c (∅, 0)) := by
            linarith [hmaster, hterm1]
          have hcompat' : Compat consumed (addC c ((∅, 0) : Prof n)) := by
            refine ⟨hinv.compat.1, ?_⟩
            cases c with
            | some i =>
                rw [addC_some]
                refine Finset.disjoint_insert_right.2 ⟨?_, by simp⟩
                have hi : i ∈ (lev (some i :: rest) : Prof n).1 := by
                  rw [lev_cons, addC_some]; exact mem_insert_self _ _
                exact fun hcon => (Finset.disjoint_left.1 hinv.compat.2 hcon) hi
            | none => simp
          have hall' : ∀ i, c = some i → ∀ c' ∈ consumed, c' ≠ none := by
            rintro i rfl c' hc' rfl
            have hz := hinv.nones none hc' rfl
            have hi : i ∈ someSet (some i :: rest) := mem_insert_self _ _
            rw [hz] at hi
            exact absurd hi (notMem_empty i)
          have hslen : consumed.length ≤ D.kk := by
            have h1 := hinv.len
            rw [hszcons] at h1
            omega
          have hDsq2 : D.Dsq consumed (addC c (∅, 0))
              ≤ K * D.beta consumed * (D.R * D.Hz.card / D.w' c) := by
            refine le_trans (Dsq_single_le hD hcompat' hall') ?_
            rw [D.prodW_eq_beta consumed]
            have hfac : (0 : ℝ) ≤ D.R * D.Hz.card / D.w' c := by
              have := hD.hR.le
              positivity
            have hpow : (2 : ℝ) ^ consumed.length * (2 * D.kap) ^ consumed.length * D.beta consumed
                ≤ K * D.beta consumed := by
              have h1 : (2 : ℝ) ^ consumed.length * (2 * D.kap) ^ consumed.length
                  = (4 * D.kap) ^ consumed.length := by
                rw [← mul_pow]; ring_nf
              rw [h1]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ D.one_le_four_kap hslen) hβ.le
            calc (2 : ℝ) ^ consumed.length * ((2 * D.kap) ^ consumed.length * D.beta consumed) *
                  (D.R * D.Hz.card / D.w' c)
                = ((2 : ℝ) ^ consumed.length * (2 * D.kap) ^ consumed.length * D.beta consumed) *
                    (D.R * D.Hz.card / D.w' c) := by ring
              _ ≤ (K * D.beta consumed) * (D.R * D.Hz.card / D.w' c) :=
                  mul_le_mul_of_nonneg_right hpow hfac
          have hfinal : D.beta consumed * D.Hz.card / 2
              ≤ st.W.card * (K * D.beta consumed * (D.R * D.Hz.card / D.w' c)) := by
            have h1 : (𝓖.card : ℝ) / 2
                ≤ st.W.card * (K * D.beta consumed * (D.R * D.Hz.card / D.w' c)) :=
              le_trans hWD (mul_le_mul_of_nonneg_left hDsq2 hWnn)
            linarith [hinv.big, h1]
          have hstep : (D.w' c : ℝ) * (D.beta consumed * D.Hz.card / 2)
              ≤ (D.w' c : ℝ) *
                (st.W.card * (K * D.beta consumed * (D.R * D.Hz.card / D.w' c))) :=
            mul_le_mul_of_nonneg_left hfinal hw'pos.le
          have heq : (D.w' c : ℝ) *
              (st.W.card * (K * D.beta consumed * (D.R * D.Hz.card / D.w' c)))
              = (D.beta consumed * D.Hz.card) * (st.W.card * K * D.R) := by
            field_simp
          rw [heq] at hstep
          have hbh : (0 : ℝ) < D.beta consumed * D.Hz.card := mul_pos hβ hH
          have hfinal2 : (D.w' c : ℝ) / 2 ≤ st.W.card * K * D.R := by
            refine le_of_mul_le_mul_left ?_ hbh
            calc (D.beta consumed * D.Hz.card) * ((D.w' c : ℝ) / 2)
                = (D.w' c : ℝ) * (D.beta consumed * D.Hz.card / 2) := by ring
              _ ≤ _ := hstep
          linarith [hfinal2]

/-! ### Determinacy: the descent is a function of the fingerprint -/

/-- Two descents that differ only in the independent set answering the queries. -/
structure SameDesc (D D' : Descent α n) : Prop where
  /-- Same vertex classes. -/
  C : D.C = D'.C
  /-- Same budget. -/
  b : D.b = D'.b
  /-- Same parameter `m`. -/
  m : D.m = D'.m
  /-- Same parameter `q`. -/
  q : D.q = D'.q
  /-- Same constant. -/
  R : D.R = D'.R
  /-- Same family. -/
  Hz : D.Hz = D'.Hz
  /-- Same profile. -/
  z : D.z = D'.z

namespace SameDesc

variable {D D' : Descent α n}

lemma w_eq (h : SameDesc D D') : D.w = D'.w := by unfold Descent.w; rw [h.C, h.m]

lemma wt_eq (h : SameDesc D D') : D.wt = D'.wt := by
  funext y; unfold Descent.wt; rw [h.C, h.m]

lemma Phi_eq (h : SameDesc D D') : D.Phi = D'.Phi := by
  funext y; unfold Descent.Phi; rw [h.R, h.Hz, h.b, h.m, h.q, h.wt_eq]

lemma Dsq_eq (h : SameDesc D D') (L : List (Coord n)) : D.Dsq L = D'.Dsq L := by
  unfold Descent.Dsq; rw [h.Phi_eq, h.b, h.w_eq]

lemma kk_eq (h : SameDesc D D') : D.kk = D'.kk := by unfold Descent.kk; rw [h.z]

lemma kap_eq (h : SameDesc D D') : D.kap = D'.kap := by unfold Descent.kap; rw [h.kk_eq]

lemma beta_eq (h : SameDesc D D') (L : List (Coord n)) : D.beta L = D'.beta L := by
  induction L with
  | nil => rw [Descent.beta_nil, Descent.beta_nil]
  | cons c L ih => rw [Descent.beta_cons, Descent.beta_cons, ih, h.b, h.kap_eq, h.w_eq]

lemma mkRound (h : SameDesc D D') (c : Coord n) (consumed rest : List (Coord n)) (P : Finset α)
    (𝓖 : Finset (Finset α)) :
    Round.SameData (D.mkRound c consumed rest P 𝓖) (D'.mkRound c consumed rest P 𝓖) :=
  ⟨h.C, rfl, rfl, h.b, h.m, rfl, h.Dsq_eq consumed, h.Dsq_eq (c :: consumed), rfl⟩

end SameDesc

variable (D)

lemma descend_sub : ∀ (rest consumed : List (Coord n)) (P : Finset α)
    (𝓖 : Finset (Finset α)), P ⊆ (D.descend consumed rest P 𝓖).1 := by
  intro rest
  induction rest with
  | nil => intro consumed P 𝓖; rw [descend]
  | cons c rest ih =>
      intro consumed P 𝓖
      rw [descend]
      split_ifs
      · exact subset_union_left.trans (ih _ _ _)
      · exact subset_union_left

variable {D}

/-- **Determinacy**: the descent depends on the independent set only through the fingerprint it
produces. -/
lemma descend_congr {D D' : Descent α n} (h : SameDesc D D') {A : Finset α} (hAI : A ⊆ D.I)
    (hAI' : A ⊆ D'.I) :
    ∀ (rest consumed : List (Coord n)) (P : Finset α) (𝓖 : Finset (Finset α)),
      (D.descend consumed rest P 𝓖).1 ⊆ A → (D'.descend consumed rest P 𝓖).1 ⊆ A →
      D.descend consumed rest P 𝓖 = D'.descend consumed rest P 𝓖 := by
  intro rest
  induction rest with
  | nil => intro consumed P 𝓖 _ _; rw [descend, descend]
  | cons c rest ih =>
      intro consumed P 𝓖 hA hA'
      have hSA : ((D.mkRound c consumed rest P 𝓖).final).S ⊆ A := by
        intro u hu
        refine hA ?_
        rw [descend]
        split_ifs
        · exact D.descend_sub rest (c :: consumed) _ _ (mem_union_right _ hu)
        · exact mem_union_right _ hu
      have hSA' : ((D'.mkRound c consumed rest P 𝓖).final).S ⊆ A := by
        intro u hu
        refine hA' ?_
        rw [descend]
        split_ifs
        · exact D'.descend_sub rest (c :: consumed) _ _ (mem_union_right _ hu)
        · exact mem_union_right _ hu
      have hfin := Round.final_congr (h.mkRound c consumed rest P 𝓖) hAI hAI' hSA hSA'
      have hbeta : D.beta (c :: consumed) * D.Hz.card = D'.beta (c :: consumed) * D'.Hz.card := by
        rw [h.beta_eq, h.Hz]
      rw [descend] at hA ⊢
      rw [descend] at hA' ⊢
      rw [hfin, hbeta] at hA ⊢
      split_ifs at hA hA' ⊢ with hcond
      · exact ih _ _ _ hA hA'
      · rfl

end Descent

/-! ### The path of coordinates -/

/-- The list of coordinates that the descent lowers, for a profile `z`: the early classes met by
`z` in increasing order, followed by `z_r` copies of the last class. -/
def coords (z : Prof n) : List (Coord n) :=
  (z.1.sort (· ≤ ·)).map some ++ List.replicate z.2 none

@[simp] lemma someSet_replicate (k : ℕ) : someSet (List.replicate k (none : Coord n)) = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact ih

@[simp] lemma noneCount_replicate (k : ℕ) : noneCount (List.replicate k (none : Coord n)) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp only [noneCount, ih]

lemma someSet_append (l : List (Fin n)) (k : ℕ) :
    someSet (l.map some ++ List.replicate k none) = l.toFinset := by
  induction l with
  | nil => simp [someSet_replicate]
  | cons i l ih => simp only [List.map_cons, List.cons_append, someSet, ih, List.toFinset_cons]

lemma noneCount_append (l : List (Fin n)) (k : ℕ) :
    noneCount (l.map some ++ List.replicate k none) = k := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.cons_append, noneCount, ih]

lemma proper_append (l : List (Fin n)) (hl : l.Nodup) (k : ℕ) :
    Proper (l.map some ++ List.replicate k none) := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.nil_append]
      induction k with
      | zero => trivial
      | succ k ih => exact ⟨by simp, ih⟩
  | cons i l ih =>
      rw [List.nodup_cons] at hl
      refine ⟨?_, ih hl.2⟩
      change i ∉ someSet (l.map some ++ List.replicate k none)
      rw [someSet_append]
      simpa using hl.1

lemma pairwise_append (l : List (Fin n)) (hl : List.Pairwise (· ≤ ·) l) (k : ℕ) :
    List.Pairwise cle (l.map some ++ List.replicate k none) := by
  have hrep : List.Pairwise cle (List.replicate k (none : Coord n)) := by
    induction k with
    | zero => exact List.Pairwise.nil
    | succ k ih =>
        rw [List.replicate_succ, List.pairwise_cons]
        exact ⟨fun b hb => by
          rw [List.eq_of_mem_replicate hb]
          exact cle_refl _, ih⟩
  refine List.pairwise_append.2 ⟨?_, hrep, ?_⟩
  · rw [List.pairwise_map]
    exact hl
  · intro a ha b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
    rw [List.eq_of_mem_replicate hb]
    trivial

lemma lev_coords (z : Prof n) : lev (coords z) = z := by
  refine Prod.ext ?_ ?_
  · rw [lev, coords, someSet_append, Finset.sort_toFinset]
  · rw [lev, coords, noneCount_append]

lemma proper_coords (z : Prof n) : Proper (coords z) :=
  proper_append _ (Finset.sort_nodup _ _) _

lemma sorted_coords (z : Prof n) : List.Pairwise cle (coords z) :=
  pairwise_append _ (Finset.pairwise_sort _ _) _


end AsymmetricContainers
