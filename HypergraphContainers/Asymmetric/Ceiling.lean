/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Basic

/-!
# The degree ceilings along a profile path

The descent lowers one coordinate of the profile per round.  The list of coordinates already
lowered, most recent first, determines the *ceilings* `Dseq` bounding the degrees of the current
family: they start from the degree bound `Φ` of the original hypergraph and obey the recursion
`D_{x - eᵢ}(z) = max (2 D_x(z + eᵢ)) ((b / wᵢ) D_x(z))`.

## Main definitions

* `AsymmetricContainers.someSet`, `AsymmetricContainers.noneCount`,
  `AsymmetricContainers.lev` : the profile described by a list of coordinates.
* `AsymmetricContainers.Dseq` : the ceilings.
* `AsymmetricContainers.prodW` : the scale `∏ b / wᵢ` accumulated along a list.

## Main results

* `AsymmetricContainers.Dseq_le` : the ceilings are bounded by
  `2 ^ |L| * (∏ b / wᵢ) * P`, for any `P` dominating `Φ` and multiplicative along the path.
-/

open Finset

namespace AsymmetricContainers

variable {n : ℕ}

/-- The early coordinates occurring in a list. -/
def someSet : List (Coord n) → Finset (Fin n)
  | [] => ∅
  | some i :: L => insert i (someSet L)
  | none :: L => someSet L

/-- The number of last coordinates occurring in a list. -/
def noneCount : List (Coord n) → ℕ
  | [] => 0
  | some _ :: L => noneCount L
  | none :: L => noneCount L + 1

/-- The profile described by a list of coordinates. -/
def lev (L : List (Coord n)) : Prof n := (someSet L, noneCount L)

@[simp] lemma lev_nil : lev ([] : List (Coord n)) = (∅, 0) := rfl

@[simp] lemma lev_cons (c : Coord n) (L : List (Coord n)) : lev (c :: L) = addC c (lev L) := by
  cases c <;> rfl

/-- A list of coordinates in which no early coordinate is repeated. -/
def Distinct : List (Coord n) → Prop
  | [] => True
  | some i :: L => i ∉ someSet L ∧ Distinct L
  | none :: L => Distinct L

/-- A list of coordinates none of which occurs in the profile `y`, and none of which repeats. -/
def Compat (L : List (Coord n)) (y : Prof n) : Prop := Distinct L ∧ Disjoint (someSet L) y.1

lemma Compat.nil (y : Prof n) : Compat [] y := ⟨trivial, by simp [someSet]⟩

lemma Compat.of_cons {c : Coord n} {L : List (Coord n)} {y : Prof n} (h : Compat (c :: L) y) :
    Compat L y := by
  cases c with
  | some i => exact ⟨h.1.2, (Finset.disjoint_insert_left.1 h.2).2⟩
  | none => exact ⟨h.1, h.2⟩

lemma Compat.addC {c : Coord n} {L : List (Coord n)} {y : Prof n} (h : Compat (c :: L) y) :
    Compat L (addC c y) := by
  cases c with
  | some i =>
      refine ⟨h.1.2, ?_⟩
      rw [addC_some]
      exact Finset.disjoint_insert_right.2 ⟨h.1.1, (Finset.disjoint_insert_left.1 h.2).2⟩
  | none => exact ⟨h.1, h.2⟩

lemma Compat.head_notMem {i : Fin n} {L : List (Coord n)} {y : Prof n}
    (h : Compat (some i :: L) y) : i ∉ y.1 :=
  (Finset.disjoint_insert_left.1 h.2).1

variable (Φ : Prof n → ℝ) (b : ℕ) (w : Coord n → ℕ)

/-- The degree ceilings after lowering the coordinates of `L`, most recent first. -/
noncomputable def Dseq : List (Coord n) → Prof n → ℝ
  | [], y => Φ y
  | c :: L, y => max (2 * Dseq L (addC c y)) (((b : ℝ) / w c) * Dseq L y)

@[simp] lemma Dseq_nil (y : Prof n) : Dseq Φ b w [] y = Φ y := rfl

@[simp] lemma Dseq_cons (c : Coord n) (L : List (Coord n)) (y : Prof n) :
    Dseq Φ b w (c :: L) y = max (2 * Dseq Φ b w L (addC c y)) (((b : ℝ) / w c) * Dseq Φ b w L y) :=
  rfl

/-- The accumulated scale `∏ b / wᵢ` along a list of coordinates. -/
noncomputable def prodW : List (Coord n) → ℝ
  | [] => 1
  | c :: L => ((b : ℝ) / w c) * prodW L

@[simp] lemma prodW_nil : prodW b w ([] : List (Coord n)) = 1 := rfl

@[simp] lemma prodW_cons (c : Coord n) (L : List (Coord n)) :
    prodW b w (c :: L) = ((b : ℝ) / w c) * prodW b w L := rfl

lemma prodW_pos (hb : 0 < b) (hw : ∀ c, 0 < w c) (L : List (Coord n)) : 0 < prodW b w L := by
  induction L with
  | nil => simp
  | cons c L ih =>
      have : (0 : ℝ) < (b : ℝ) / w c := div_pos (by exact_mod_cast hb) (by exact_mod_cast hw c)
      exact mul_pos this ih

variable {Φ b w}

lemma Dseq_nonneg (hb : 0 < b) (_hw : ∀ c, 0 < w c) (hΦ : ∀ y, 0 ≤ Φ y) :
    ∀ (L : List (Coord n)) (y : Prof n), 0 ≤ Dseq Φ b w L y := by
  intro L
  induction L with
  | nil => exact hΦ
  | cons c L ih =>
      intro y
      refine le_trans ?_ (le_max_right (2 * Dseq Φ b w L (addC c y))
        (((b : ℝ) / w c) * Dseq Φ b w L y))
      exact mul_nonneg (by positivity) (ih y)

/-- **The ceiling bound**: along a path of coordinates the ceilings stay below
`2 ^ |L| * (∏ b / wᵢ)` times any function dominating `Φ` and multiplicative along the path. -/
lemma Dseq_le {P : Prof n → ℝ} {Allowed : Coord n → Prop} (hb : 0 < b) (hw : ∀ c, 0 < w c)
    (hPnn : ∀ y, 0 ≤ P y)
    (hstep : ∀ (c : Coord n) (y : Prof n), Allowed c → (∀ i, c = some i → i ∉ y.1) →
      P (addC c y) = ((b : ℝ) / w c) * P y)
    (hbase : ∀ y, Φ y ≤ P y) :
    ∀ (L : List (Coord n)) (y : Prof n), Compat L y → (∀ c ∈ L, Allowed c) →
      Dseq Φ b w L y ≤ 2 ^ L.length * prodW b w L * P y := by
  intro L
  induction L with
  | nil => intro y _ _; simpa using hbase y
  | cons c L ih =>
      intro y hcompat hall
      have hwc : (0 : ℝ) < (b : ℝ) / w c :=
        div_pos (by exact_mod_cast hb) (by exact_mod_cast hw c)
      have hstep' : P (addC c y) = ((b : ℝ) / w c) * P y := by
        refine hstep c y (hall c (List.mem_cons_self ..)) ?_
        rintro i rfl
        exact hcompat.head_notMem
      have hL : ∀ c' ∈ L, Allowed c' := fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')
      have h1 := ih (addC c y) hcompat.addC hL
      have h2 := ih y hcompat.of_cons hL
      have hprod : (0 : ℝ) < prodW b w L := prodW_pos b w hb hw L
      have hpow : (0 : ℝ) < 2 ^ L.length := by positivity
      rw [Dseq_cons, prodW_cons, List.length_cons]
      refine max_le ?_ ?_
      · rw [hstep'] at h1
        calc 2 * Dseq Φ b w L (addC c y)
            ≤ 2 * (2 ^ L.length * prodW b w L * (((b : ℝ) / w c) * P y)) := by linarith
          _ = 2 ^ (L.length + 1) * (((b : ℝ) / w c) * prodW b w L) * P y := by
              rw [pow_succ]; ring
      · have : ((b : ℝ) / w c) * Dseq Φ b w L y
            ≤ ((b : ℝ) / w c) * (2 ^ L.length * prodW b w L * P y) :=
          mul_le_mul_of_nonneg_left h2 hwc.le
        refine le_trans this ?_
        have hnn : (0 : ℝ) ≤ ((b : ℝ) / w c) * (2 ^ L.length * prodW b w L * P y) :=
          mul_nonneg hwc.le (mul_nonneg (mul_nonneg hpow.le hprod.le) (hPnn y))
        calc ((b : ℝ) / w c) * (2 ^ L.length * prodW b w L * P y)
            ≤ 2 * (((b : ℝ) / w c) * (2 ^ L.length * prodW b w L * P y)) := by linarith
          _ = 2 ^ (L.length + 1) * (((b : ℝ) / w c) * prodW b w L) * P y := by
              rw [pow_succ]; ring

end AsymmetricContainers
