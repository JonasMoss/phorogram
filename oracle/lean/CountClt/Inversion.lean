module

public import CountClt.Field
public import Count.Condition
import Mathlib.Tactic

/-! # From the Poisson model to a fixed sample size by Fourier inversion

The sample size N is an integer. So the event N = n is an integral over the phases e^{iv(N-n)}. This
is formula (8.2) of `oracle/notes/clt-lean.md`. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- The integral of a phase with an integer frequency over one period. -/
theorem integral_phase (k : ℤ) :
    ∫ v in -Real.pi..Real.pi, Complex.exp (Complex.I * (v * k : ℝ)) =
      ((if k = 0 then 2*Real.pi else 0 : ℝ) : ℂ) := by
  split_ifs with h
  · subst h; push_cast; simp; ring
  · have hk : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    have e (v : ℝ) : Complex.exp (Complex.I * (v * k : ℝ)) = Complex.exp (Complex.I * k * v) := by
      congr 1; push_cast; ring
    simp only [e]
    rw [integral_exp_mul_complex hk, Complex.ofReal_zero, div_eq_zero_iff, sub_eq_zero]
    left
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩

/-- **Inversion for an integer variable.** -/
theorem inversion_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {N : Ω → ℤ} (hN : Measurable N) {H : Ω → ℂ} (hH : Integrable H P) :
    ∫ v in -Real.pi..Real.pi, ∫ w, H w * Complex.exp (Complex.I * (v * N w : ℝ)) ∂P =
      2*Real.pi * ∫ w in {w | N w = 0}, H w ∂P := by
  have hs : MeasurableSet {w | N w = 0} := hN (measurableSet_singleton 0)
  have hNr : Measurable fun w => (N w : ℝ) := (measurable_of_countable _).comp hN
  have hint : Integrable (Function.uncurry fun (v : ℝ) w =>
      H w * Complex.exp (Complex.I * (v * N w : ℝ)))
      ((volume.restrict (uIoc (-Real.pi) Real.pi)).prod P) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
    refine (hH.comp_snd (volume.restrict (uIoc (-Real.pi) Real.pi))).mul_bdd (c := 1) ?_
      (ae_of_all _ fun p => ?_)
    · have : Measurable fun p : ℝ × Ω => Complex.exp (Complex.I * (p.1 * N p.2 : ℝ)) := by
        have : Measurable fun p : ℝ × Ω => (N p.2 : ℝ) := hNr.comp measurable_snd
        fun_prop
      exact this.aestronglyMeasurable
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [intervalIntegral_integral_swap hint, ← integral_const_mul, ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [intervalIntegral.integral_const_mul, integral_phase]
  by_cases h : N w = 0
  · simp [h, mul_comm]
  · simp [h]

/-- Exact expectation on one stratum of the Poisson mixture, for complex statistics. -/
theorem poissonSample_integral_complex {μ : Measure ℝ} {r : ℝ≥0} {H : Batch → ℂ}
    (hH : Measurable H) (n : ℕ) : ∫ w in {w | w.1 = n}, H w ∂poissonSample μ r =
      (poissonMeasure r).real {n} * ∫ x, H (draw n x) ∂iidLaw μ n := by
  rw [poissonSample_restrict, integral_smul_measure,
    integral_map (measurable_draw n).aemeasurable hH.aestronglyMeasurable, Complex.real_smul]
  rfl

/-- **The inversion (8.2)**, for the rate r and any sample size n. -/
theorem inversion (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) (n : ℕ) {H : Batch → ℂ}
    (hH : Measurable H) (hi : Integrable H (poissonSample μ r)) :
    2*Real.pi * ((poissonMeasure r).real {n} * ∫ x, H (draw n x) ∂iidLaw μ n) =
      ∫ v in -Real.pi..Real.pi,
        ∫ w, H w * Complex.exp (Complex.I * (v * (w.1 - n) : ℝ)) ∂poissonSample μ r := by
  have hN : Measurable fun w : Batch => (w.1:ℤ) - n :=
    (measurable_of_countable fun k : ℕ => (k:ℤ) - n).comp measurable_size
  have h := inversion_int hN hi
  have e : {w : Batch | (w.1:ℤ) - n = 0} = {w | w.1 = n} := by
    ext w; simp only [mem_ofPred_eq]; omega
  rw [e, poissonSample_integral_complex hH] at h
  rw [← h]
  push_cast
  rfl

/-- The inversion in the scale √n, for the rate n. -/
theorem inversion_scaled (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {H : Batch → ℂ} (hH : Measurable H) (hi : Integrable H (poissonSample μ n)) :
    2*Real.pi*√n * ((poissonMeasure n).real {n} * ∫ x, H (draw n x) ∂iidLaw μ n) =
      ∫ u in -(Real.pi*√n)..Real.pi*√n,
        ∫ w, H w * Complex.exp (Complex.I * (u * ((w.1 - n)/√n) : ℝ)) ∂poissonSample μ n := by
  have hs : (0:ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h := intervalIntegral.integral_comp_mul_right (a := -Real.pi) (b := Real.pi)
    (fun u : ℝ => ∫ w, H w * Complex.exp (Complex.I * (u * ((w.1 - n)/√n) : ℝ))
      ∂poissonSample μ n) hs.ne'
  have e (v : ℝ) (w : Batch) : v*√n*(((w.1:ℝ) - n)/√n) = v*(w.1 - n) := by field_simp
  simp only [e] at h
  rw [← inversion μ n n hH hi, neg_mul, Complex.real_smul] at h
  have hs' : ((√n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 := congrArg (fun z : ℂ => ((√n : ℝ) : ℂ) * z) h
  simp only [Complex.ofReal_inv, mul_inv_cancel_left₀ hs'] at h2
  rw [← h2]; ring

/-- **The mean for a fixed sample size** as a quotient of two integrals over Poisson means. -/
theorem inversion_quotient (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {H : Batch → ℂ} (hH : Measurable H) (hi : Integrable H (poissonSample μ n)) :
    (∫ x, H (draw n x) ∂iidLaw μ n) *
      (∫ u in -(Real.pi*√n)..Real.pi*√n,
        ∫ w : Batch, Complex.exp (Complex.I * (u * ((w.1 - n)/√n) : ℝ)) ∂poissonSample μ n) =
      ∫ u in -(Real.pi*√n)..Real.pi*√n,
        ∫ w, H w * Complex.exp (Complex.I * (u * ((w.1 - n)/√n) : ℝ)) ∂poissonSample μ n := by
  have h1 := inversion_scaled μ hn (H := fun _ => 1) measurable_const (integrable_const _)
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at h1
  rw [← h1, ← inversion_scaled μ hn hH hi]
  ring

end OracleCount.CLT
