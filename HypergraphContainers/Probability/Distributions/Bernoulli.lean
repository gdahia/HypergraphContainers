/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Symmetry of the Bernoulli measure

This file complements `Mathlib.Probability.Distributions.Bernoulli`. Exchanging the two values of
the Bernoulli measure `Ber(x, y, p)` replaces `p` by `σ p = 1 - p`.

## Main statements

* `ProbabilityTheory.bernoulliMeasure_symm`: `Ber(x, y, σ p) = Ber(y, x, p)`.
-/

public section

open MeasureTheory Measure unitInterval

namespace ProbabilityTheory

/-- Exchanging the two values of a Bernoulli measure exchanges `p` and `σ p`. -/
lemma bernoulliMeasure_symm {X : Type*} [MeasurableSpace X] (x y : X) (p : I) :
    Ber(x, y, σ p) = Ber(y, x, p) := by
  rw [bernoulliMeasure_def, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]

end ProbabilityTheory
