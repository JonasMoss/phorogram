/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Levy/Basic.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import TauCeti.Probability.Distributions.InverseGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.WithDensity

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal

namespace TauCeti

namespace Probability

variable {m c x : ℝ}

/-- The Lévy law with location `m` and scale `c`: the inverse-gamma law of shape `1 / 2` and scale
`c / 2`, translated by `m`. It is the zero measure if `c ≤ 0`. This is the Lévy distribution, not a
Lévy measure in the sense of the Lévy–Khintchine formula (see `stableLevyMeasure`). -/
def levyMeasure (m c : ℝ) : Measure ℝ :=
  (inverseGammaMeasure (1 / 2) (c / 2)).map (m + ·)

/-- The defining translation of the inverse-gamma law. -/
theorem levyMeasure_def (m c : ℝ) :
    levyMeasure m c = (inverseGammaMeasure (1 / 2) (c / 2)).map (m + ·) := (rfl)

/-- A Lévy law with positive scale is a probability measure. -/
theorem isProbabilityMeasure_levyMeasure (hc : 0 < c) (m : ℝ) :
    IsProbabilityMeasure (levyMeasure m c) := by
  let _ := isProbabilityMeasure_inverseGammaMeasure one_half_pos (half_pos hc)
  rw [levyMeasure_def]
  infer_instance

/-- A Lévy law gives no mass to the half-line `(-∞, m]` at and below its location. -/
@[simp]
theorem levyMeasure_Iic_self (m c : ℝ) : levyMeasure m c (Iic m) = 0 := by
  have hpre : (m + ·) ⁻¹' Iic m = Iic (0 : ℝ) := by
    ext y
    simp
  rw [levyMeasure_def, Measure.map_apply (measurable_const_add m) measurableSet_Iic, hpre,
    inverseGammaMeasure_Iic_zero]

/-- A Lévy variable lies strictly above its location almost surely. -/
theorem ae_lt_levyMeasure (m c : ℝ) : ∀ᵐ x ∂levyMeasure m c, m < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using levyMeasure_Iic_self m c

/-- The real-valued Lévy density. It vanishes unless the scale is positive and the sample point
lies above the location. -/
def levyPDFReal (m c x : ℝ) : ℝ :=
  if 0 < c ∧ m < x then
    √(c / (2 * π)) * (x - m) ^ (-(3 / 2 : ℝ)) * exp (-c / (2 * (x - m)))
  else 0

/-- The Lévy density, valued in `ℝ≥0∞`. -/
def levyPDF (m c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (levyPDFReal m c x)

/-- The `ℝ≥0∞`-valued Lévy density is the coercion of the real-valued one. -/
theorem levyPDF_eq_ofReal (m c x : ℝ) :
    levyPDF m c x = ENNReal.ofReal (levyPDFReal m c x) := (rfl)

/-- The real Lévy density has its usual formula above the location, at every scale: for a
nonpositive scale both sides vanish. -/
@[simp]
theorem levyPDFReal_of_lt (hx : m < x) :
    levyPDFReal m c x =
      √(c / (2 * π)) * (x - m) ^ (-(3 / 2 : ℝ)) * exp (-c / (2 * (x - m))) := by
  rcases lt_or_ge 0 c with hc | hc
  · simp [levyPDFReal, hc, hx]
  · have hsqrt : √(c / (2 * π)) = 0 :=
      Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hc (by positivity))
    simp [levyPDFReal, not_lt.mpr hc, hsqrt]

/-- The Lévy density vanishes at and below the location. -/
@[simp]
theorem levyPDFReal_of_le (hx : x ≤ m) (c : ℝ) : levyPDFReal m c x = 0 := by
  simp [levyPDFReal, not_lt.mpr hx]

/-- The Lévy density vanishes for a nonpositive scale. -/
@[simp]
theorem levyPDFReal_of_nonpos (hc : c ≤ 0) (m x : ℝ) : levyPDFReal m c x = 0 := by
  simp [levyPDFReal, not_lt.mpr hc]

/-- The Lévy density is the inverse-gamma density of shape `1 / 2` and scale `c / 2` at the
translated point `x - m`. -/
theorem levyPDFReal_eq_inverseGammaPDFReal (m c x : ℝ) :
    levyPDFReal m c x = inverseGammaPDFReal (1 / 2) (c / 2) (x - m) := by
  by_cases hc : 0 < c
  · rcases le_or_gt x m with hx | hx
    · rw [levyPDFReal_of_le hx, inverseGammaPDFReal_of_nonpos (sub_nonpos.mpr hx)]
    · rw [levyPDFReal_of_lt hx,
        inverseGammaPDFReal_of_pos one_half_pos (half_pos hc) (sub_pos.mpr hx),
        Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_div' _ pi_pos.le,
        div_div]
      congr 2
      · norm_num
      · field_simp
  · rw [levyPDFReal_of_nonpos (not_lt.mp hc),
      inverseGammaPDFReal_of_not_pos (fun h ↦ hc (by linarith [h.2]))]

/-- The real-valued Lévy density is nonnegative. -/
theorem levyPDFReal_nonneg (m c x : ℝ) : 0 ≤ levyPDFReal m c x := by
  rw [levyPDFReal_eq_inverseGammaPDFReal]
  exact inverseGammaPDFReal_nonneg _ _ _

/-- The real Lévy density is measurable in the sample point. -/
@[fun_prop]
theorem measurable_levyPDFReal (m c : ℝ) : Measurable (levyPDFReal m c) := by
  simp_rw [funext (levyPDFReal_eq_inverseGammaPDFReal m c)]
  exact (measurable_inverseGammaPDFReal _ _).comp (measurable_sub_const m)

/-- **The density of a Lévy law**, including the zero density at a nonpositive scale. -/
theorem levyMeasure_eq_withDensity (m c : ℝ) :
    levyMeasure m c = volume.withDensity (levyPDF m c) := by
  have hadd : (m + ·) = (· + m) := funext fun x ↦ add_comm m x
  rw [levyMeasure_def, hadd, inverseGammaMeasure_eq_withDensity, Measure.map_add_right_withDensity]
  congr 1
  funext x
  rw [levyPDF_eq_ofReal, levyPDFReal_eq_inverseGammaPDFReal, inverseGammaPDF_eq_ofReal]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- **Positive affine transport.** For `b > 0`, the law of `a + b X` for a Lévy variable `X` with
location `m` and scale `c` is the Lévy law with location `a + b * m` and scale `b * c`. The
identity also respects the nonpositive-scale zero-measure branch. -/
theorem map_affine_levyMeasure {b : ℝ} (hb : 0 < b) (a m c : ℝ) :
    (levyMeasure m c).map (fun x ↦ a + b * x) = levyMeasure (a + b * m) (b * c) := by
  have hfun : (fun x : ℝ ↦ a + b * x) ∘ (m + ·) = (a + b * m + ·) ∘ (b * ·) := by
    funext x
    simp only [Function.comp_apply]
    ring
  rw [levyMeasure_def, levyMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), hfun,
    ← Measure.map_map (by fun_prop) (by fun_prop), inverseGammaMeasure_map_const_mul hb,
    mul_div_assoc]

/-- Every Lévy law with positive scale is an affine image of the standard Lévy law. -/
theorem levyMeasure_eq_map_affine_levyMeasure_zero_one (hc : 0 < c) (m : ℝ) :
    levyMeasure m c = (levyMeasure 0 1).map (fun x ↦ m + c * x) := by
  rw [map_affine_levyMeasure hc, mul_zero, add_zero, mul_one]

end Probability

end TauCeti
