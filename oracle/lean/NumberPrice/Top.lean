import NumberPrice.Value
import CountCurve.TopMean
import Penalised.FastScanPair
import Penalised.Homogeneous

/-! # The score at the largest number of bins -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk

/-- The mean cost of a bin of length one: bias θ²/12, and one unit gained from noise. -/
theorem unit_zero (θ : ℝ) : unit θ 0 = θ^2/12 - 1 := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hs := mean_neg (p := 0) θ h0 1
  have i1 := value_int_signed θ 0 h0 1
  have i2 := value_int_signed (-θ) 0 h0 1
  have hn : ∫ W : Path, (W 1 - W 0)^2 ∂wiener = 1 := by
    have hl := Extreme.Fast.ScanCovariance.standard (a := 0) (b := 1) le_rfl zero_lt_one
    have := hl.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)
    have hv : ∫ x, x^2 ∂gaussianReal 0 1 = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral (by fun_prop)] at this
      simpa using this
    rw [hv] at this
    simpa [Extreme.Fast.ScanCovariance.Z, Function.comp_def] using this
  have key : unit θ 0 + unit (-θ) 0 = 2*(θ^2/12 - 1) := by
    unfold unit mean
    rw [← integral_add i1 i2]
    have e : ∀ W : Path, value θ 0 0 1 W + value (-θ) 0 0 1 W = 2*(θ^2/12) - 2*(W 1 - W 0)^2 := fun W => by
      simp only [value_unit, cost, Local.bias, Local.noise, Local.cross]; ring
    have hi : Integrable (fun W : Path => 2*(W 1 - W 0)^2) wiener := by
      have := (integrable_const (2*(θ^2/12))).sub (i1.add i2)
      refine this.congr (ae_of_all _ fun W => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, e]; ring
    simp_rw [e]
    rw [integral_sub (integrable_const _) hi, integral_const_mul (2:ℝ) (fun W : Path => (W 1 - W 0)^2), hn]
    simp; ring
  change unit (-θ) 0 = unit θ 0 at hs
  linarith

variable {f : ℝ → ℝ} {c : ℝ}

/-- At the largest number of bins loss and score differ by two. -/
theorem flat_zero (h : FactorFour.Density f) (hc : 0 < c) :
    flat (sl f c) (ext f) 0 = packedLoss f c - 2 := by
  have e : flat (sl f c) (ext f) 0 = ∫ y in (0:ℝ)..1, (c^3/12*(deriv f y)^2 - f y) := by
    unfold flat
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with y hy1 hy
    rw [uIoc_of_le zero_le_one] at hy
    have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have hf := h.pos y hy'
    have hd : der f y = deriv f y := by
      unfold der
      rw [clip_eq hy']
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 (lt_of_le_of_ne hy.2 hy1))
    rw [unit_zero, sl, ext_eq hy', hd, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have i1 : IntervalIntegrable (fun y => c^3/12*(deriv f y)^2) volume 0 1 := by
    have h2 : IntervalIntegrable (fun y => c^3/12*(der f y)^2) volume 0 1 :=
      (((der_cont h).pow 2).const_mul _).intervalIntegrable _ _
    refine h2.congr_ae ?_
    have h1 : ∀ᵐ y ∂(volume.restrict (uIoc (0:ℝ) 1)), y ≠ 1 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [h1, ae_restrict_mem measurableSet_uIoc] with y hy1 hy
    rw [uIoc_of_le zero_le_one] at hy
    unfold der
    rw [clip_eq ⟨hy.1.le, hy.2⟩, derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 (lt_of_le_of_ne hy.2 hy1))]
  have i2 : IntervalIntegrable f volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]; exact h.smooth.continuousOn
  rw [e, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, h.mass]
  unfold packedLoss; ring

/-- The score at z = 1. -/
theorem dual_top (h : FactorFour.Density f) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ≥ 0, ∀ (D S : ℝ → ℝ) (L : ℕ) (p₀ e : ℝ), B ≤ p₀ → e ≤ min 1 (ε/2) →
      Dual (sl f c) (ext f) D S L p₀ e → |S 1 - (packedLoss f c - 2)| ≤ ε := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  obtain ⟨B, hB, hp⟩ := P.curve_packed h0 (half_pos hε)
  refine ⟨B, hB, fun D S L p₀ e hp₀ he H => ?_⟩
  obtain ⟨J, hJ, -, H⟩ := H
  obtain ⟨p, q, q0, q1, hS, -, -, qe, a1, a2, -⟩ := H 1 (by norm_num)
  have e1 : e ≤ ε/2 := he.trans (min_le_right _ _)
  have e2 : e*q ≤ ε/2 := by
    have := mul_le_mul e1 (show q ≤ 1 by linarith) q0.le (by positivity)
    linarith
  have b1 := a1 (-B) (by rw [abs_neg, abs_of_nonneg hB]; exact hp₀)
  have b2 := hp B le_rfl
  have b3 := P.curve_sub_le p
  rw [flat_zero h hc] at b2 b3
  rw [abs_le]; constructor <;> linarith

end OracleCount.CountCurve
