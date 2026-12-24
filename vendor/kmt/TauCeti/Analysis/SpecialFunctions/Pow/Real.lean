/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Analysis/SpecialFunctions/Pow/Real.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.Lipschitz

public section

open Filter Topology Asymptotics

namespace Real

/-- Dividing the base of a real power by a positive number divides the power by the same power
of that number, whatever the sign of the base. Mathlib's `Real.div_rpow` needs a nonnegative
base. -/
theorem div_rpow_of_pos_right {c : ℝ} (hc : 0 < c) (r a : ℝ) :
    (r / c) ^ a = r ^ a / c ^ a := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [rpow_def_of_neg hr, rpow_def_of_neg (div_neg_of_neg_of_pos hr hc),
      rpow_def_of_pos hc, log_div hr.ne hc.ne', sub_mul, exp_sub]
    ring
  · exact div_rpow hr hc.le a

end Real

namespace TauCeti

end TauCeti
