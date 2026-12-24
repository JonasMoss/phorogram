/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Topology/Instances/NNReal/Dyadic/Grid.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

public section

open Filter Set

open scoped ENNReal NNReal Topology

namespace TauCeti

/-- The `k`-th dyadic nonnegative rational `k / 2 ^ n` at scale `2⁻ⁿ`. -/
def dyadicNNRat (n k : ℕ) : ℚ≥0 := (k : ℚ≥0) / 2 ^ n

/-- Definitional unfolding of `dyadicNNRat`. -/
theorem dyadicNNRat_def (n k : ℕ) : dyadicNNRat n k = (k : ℚ≥0) / 2 ^ n := (rfl)

/-- Coercion of `dyadicNNRat n k` to `ℝ≥0`. -/
@[simp]
theorem coe_dyadicNNRat (n k : ℕ) : (dyadicNNRat n k : ℝ≥0) = (k : ℝ≥0) / 2 ^ n := by
  simp [dyadicNNRat_def]

end TauCeti
