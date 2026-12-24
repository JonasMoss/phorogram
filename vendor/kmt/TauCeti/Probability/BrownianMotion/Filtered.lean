/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/BrownianMotion/Filtered.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.Filtration.Comp
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Probability.Moments.Determinacy

public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `W` is a **pre-Brownian motion relative to the filtration `ℱ`** under `P`: its
finite-dimensional laws are those of Brownian motion, it is adapted to `ℱ`, and for `s ≤ t` the
increment `W t - W s` is independent of `ℱ s`. -/
structure IsFilteredPreBrownianReal (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop extends IsPreBrownianReal W P where
  /-- `W t` is `ℱ t`-measurable. -/
  adapted : Adapted ℱ W
  /-- The increment `W t - W s` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t → Indep (.comap (W t - W s) inferInstance) (ℱ s) P

namespace IsFilteredPreBrownianReal

/-- Shifting time by `s` and recentering at `W s` produces a filtered pre-Brownian motion
relative to the shifted filtration `ℱ.comp (monotone_id.const_add s)`. -/
theorem shift {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (s : ℝ≥0) :
    IsFilteredPreBrownianReal (ℱ.comp (monotone_id.const_add s))
      (fun t ω ↦ W (s + t) ω - W s ω) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.shift s
  adapted t := by
    rw [Filtration.measurable_comp_iff]
    exact (hW.adapted (s + t)).sub ((hW.adapted s).mono (ℱ.mono le_self_add) le_rfl)
  indep_sub u v huv := by
    rw [Filtration.comp_apply]
    dsimp only [id_eq]
    have heq : ((fun ω ↦ W (s + v) ω - W s ω) - fun ω ↦ W (s + u) ω - W s ω) =
        W (s + v) - W (s + u) := funext fun ω ↦ sub_sub_sub_cancel_right _ _ _
    rw [heq]
    exact hW.indep_sub (add_le_add_right huv s)

end IsFilteredPreBrownianReal

end TauCeti.Probability

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A pre-Brownian motion is a pre-Brownian motion relative to its natural filtration: by the weak
Markov property `ProbabilityTheory.IsPreBrownianReal.indepFun_shift`, the increments after time
`s` are independent of `(B u, u ≤ s)`. -/
theorem isFilteredPreBrownianReal_natural (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) :
    IsFilteredPreBrownianReal (Filtration.natural B hmeas) B P where
  toIsPreBrownianReal := hB
  adapted t := (Filtration.stronglyAdapted_natural hmeas t).measurable
  indep_sub s t hst := by
    rw [Filtration.natural_eq_comap]
    refine indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).mp (hB.indepFun_shift s)) ?_
    have : B t - B s = (fun x : ℝ≥0 → ℝ ↦ x (t - s)) ∘ fun ω u ↦ B (s + u) ω - B s ω := by
      ext ω
      simp [add_tsub_cancel_of_le hst]
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

end ProbabilityTheory.IsPreBrownianReal

namespace MeasureTheory.Adapted

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ}

end MeasureTheory.Adapted
