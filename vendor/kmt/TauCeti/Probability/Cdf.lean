/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Cdf.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Module.Cardinality

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

open scoped ENNReal NNReal

namespace ProbabilityTheory

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- The cdf of an almost-everywhere measurable pushforward is the real mass of the preimage of the
corresponding closed ray. -/
theorem cdf_map {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (label : I → ℝ) (hlabel : AEMeasurable label μ) (x : ℝ) :
    cdf (μ.map label) x = μ.real (label ⁻¹' Iic x) := by
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hlabel measurableSet_Iic]

/-- Below the level `1` some point has cumulative mass at least the level, because the cumulative
distribution function tends to `1` at `+∞`. -/
theorem nonempty_setOf_le_cdf (μ : Measure ℝ) {t : ℝ} (ht : t < 1) :
    {x : ℝ | t ≤ cdf μ x}.Nonempty :=
  ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds ht)).exists.imp fun _ h ↦ h.le

/-- Above the level `0` the points whose cumulative mass reaches the level are bounded below,
because the cumulative distribution function tends to `0` at `-∞`. -/
theorem bddBelow_setOf_le_cdf (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    BddBelow {x : ℝ | t ≤ cdf μ x} := by
  obtain ⟨a, ha⟩ :=
    eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds ht))
  refine ⟨a, fun x hx ↦ ?_⟩
  by_contra hxa
  exact absurd (ha x (not_le.mp hxa).le) (not_lt.mpr hx)

/-- The upper tail of a probability measure on the reals is one minus its cumulative distribution
function. -/
theorem measureReal_Ioi_eq_one_sub_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ν.real (Ioi x) = 1 - cdf ν x := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

/-- The left limit of the cumulative distribution function of a real probability law at a point is
the mass of the open ray to the left of that point. -/
theorem leftLim_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    leftLim (cdf ν) x = ν.real (Iio x) := by
  have h := (cdf ν).measure_Iio (tendsto_cdf_atBot ν) x
  rw [measure_cdf, sub_zero] at h
  have hnonneg : 0 ≤ leftLim (cdf ν) x :=
    (cdf_nonneg ν (x - 1)).trans ((cdf ν).mono.le_leftLim (by linarith))
  rw [measureReal_def, h, ENNReal.toReal_ofReal hnonneg]

/-- The mass of a bounded interval `Ioc a b` is the increment of the cumulative distribution
function between its endpoints. -/
theorem measureReal_Ioc_eq_cdf_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ}
    (hab : a ≤ b) : ν.real (Ioc a b) = cdf ν b - cdf ν a := by
  rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic, cdf_eq_real,
    cdf_eq_real]

end MeasureTheory.Measure

namespace Set.OrdConnected

end Set.OrdConnected

namespace TauCeti.Probability

variable {μ : Measure ℝ}

end TauCeti.Probability
