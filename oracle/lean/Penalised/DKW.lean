module

public import Count.Sample
public import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitzExt
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Cdf
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! DKW–Massart on the half-open bins used by the histogram objective.
The target law may have atoms. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} (Q : Measure ℝ) [IsProbabilityMeasure Q]

/-- Measurable Kolmogorov–Smirnov envelope, in probability units. -/
def discrepancy [NeZero n] (X : Fin n → ℝ) : ℝ :=
  kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ) Q

omit [IsProbabilityMeasure Q] in
theorem measurable_discrepancy [NeZero n] :
    Measurable (discrepancy (n := n) Q) :=
  measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q

/-- Two-sided DKW with the sharp constant 2. -/
theorem dkw [NeZero n] {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi (fun _ : Fin n => Q)).real {X | η < discrepancy Q X} ≤
      2 * Real.exp (-2 * (n : ℝ) * η ^ 2) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs := Real.sqrt_pos.mpr hp
  have h := two_sided_dkw_general (μ := Measure.pi (fun _ : Fin n => Q))
    (ν := Q) hn (X := fun i X => X i) (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
    (fun i => (measurePreserving_eval (fun _ : Fin n => Q) i).map_eq)
    (mul_nonneg hs.le hη)
  rw [mul_pow, Real.sq_sqrt hp.le, ← mul_assoc] at h
  refine (measureReal_mono ?_).trans h
  intro X hX
  change η < kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ) Q at hX
  unfold kolmogorovSmirnovDist at hX
  simp_rw [← empiricalCdfOfFintype_def X, empiricalCdfOfFintype_apply, Fintype.card_fin] at hX
  exact mul_lt_mul_of_pos_left hX hs

/-- Taking a left limit gives the same envelope at a strict-left cut,
including cuts placed on observations. -/
theorem leftCDF_sub_le_discrepancy [NeZero n] (X : Fin n → ℝ) (t : ℝ) :
    |leftCDF X t - Q.real (Iio t)| ≤ discrepancy Q X := by
  let P : Measure ℝ := TauCeti.Probability.empiricalMeasureOfFintype X
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  have h : leftCDF X t = P.real (Iio t) := by
    unfold P leftCDF
    rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iio,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum,
      Fintype.card_fin, div_eq_inv_mul]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : X i < t <;> simp [hi]
    · intro i _
      by_cases hi : X i < t <;> simp [hi]
  rw [h, ← P.leftLim_cdf, ← Q.leftLim_cdf]
  exact le_of_tendsto (((ProbabilityTheory.cdf P).mono.tendsto_leftLim t).sub
    ((ProbabilityTheory.cdf Q).mono.tendsto_leftLim t)).abs
      (Eventually.of_forall fun x => abs_cdf_sub_le_kolmogorovSmirnovDist P Q x)

/-- Uniform deterministic bound. No measurability of a random endpoint
is necessary to apply it. -/
theorem sampleMass_sub_le_discrepancy [NeZero n] (X : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b) :
    |sampleMass X a b - Q.real (Ico a b)| ≤ 2 * discrepancy Q X := by
  have he : Ico a b = Iio b \ Iio a := by
    ext x
    simp
  rw [sampleMass_eq X hab, he, measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio]
  have h₁ := abs_le.mp (leftCDF_sub_le_discrepancy Q X a)
  have h₂ := abs_le.mp (leftCDF_sub_le_discrepancy Q X b)
  apply abs_le.mpr
  constructor <;> linarith

/-- Outer probability bound over *all* intervals. -/
theorem dkw_intervals [NeZero n] {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi (fun _ : Fin n => Q)).real
      {X | ∃ a b : ℝ, a ≤ b ∧ 2 * η < |sampleMass X a b - Q.real (Ico a b)|} ≤
      2 * Real.exp (-2 * (n : ℝ) * η ^ 2) := by
  refine le_trans (measureReal_mono ?_) (dkw Q hη)
  rintro X ⟨a, b, hab, h⟩
  change η < discrepancy Q X
  linarith [sampleMass_sub_le_discrepancy Q X hab]

private theorem sq_moment_of_dkw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {n : ℕ} [NeZero n]
    (hm : Measurable Z) (h₀ : ∀ X, 0 ≤ Z X) (h₁ : ∀ X, Z X ≤ 1)
    (ht : ∀ t : ℝ, 0 ≤ t → μ.real {X | t < Z X} ≤ 2 * Real.exp (-2 * (n : ℝ) * t ^ 2)) :
    (∫ X, (Z X) ^ 2 ∂μ) ≤ 1 / (n : ℝ) := by
  have hi : Integrable (fun X => (Z X) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with X
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [h₀ X, h₁ X]
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha : -2 * (n : ℝ) < 0 := by linarith
  rw [hi.integral_eq_integral_meas_lt (Eventually.of_forall fun X => sq_nonneg _)]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), 2 * Real.exp (-2 * (n : ℝ) * t) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
        ((integrableOn_exp_mul_Ioi ha 0).const_mul 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hs := Real.sq_sqrt (le_of_lt ht')
      have hb := ht _ (Real.sqrt_nonneg t)
      rw [hs] at hb
      apply le_trans (measureReal_mono ?_) hb
      intro X hX
      change t < (Z X) ^ 2 at hX
      change Real.sqrt t < Z X
      nlinarith [h₀ X, Real.sqrt_nonneg t]
    _ = 1 / (n : ℝ) := by
      rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero]
      field_simp

/-- A finite-sample mean-square bound for the simultaneous envelope. -/
theorem discrepancy_second [NeZero n] :
    (∫ X, (discrepancy Q X) ^ 2 ∂Measure.pi (fun _ : Fin n => Q)) ≤ 1 / (n : ℝ) :=
  sq_moment_of_dkw (measurable_discrepancy Q)
    (fun _ => kolmogorovSmirnovDist_nonneg _ _)
    (fun _ => kolmogorovSmirnovDist_le_one _ _)
    (fun _ ht => dkw Q ht)

end OracleCount.Penalised
