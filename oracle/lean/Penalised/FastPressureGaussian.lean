module
public import Penalised.FastPressureScale
import Mathlib.Tactic

/-! The finite Gaussian experiment written under one Lebesgue integral, for any statistic of the scaled increments. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureGaussian
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory
open scoped Classical

abbrev Vec (m : ℕ) := Fin m → ℝ
def law (m : ℕ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
def energy {m : ℕ} (x : Vec m) := ∑ i, (x i)^2
def coeff (m : ℕ) := (√(2*π))⁻¹ ^ m
def pdf {m : ℕ} (t : ℝ) (x : Vec m) :=
  (t^m)⁻¹ * coeff m * exp (-(energy x / t^2)/2)
def mean {m : ℕ} (g : Vec m → ℝ) (t : ℝ) := ∫ z, g (t • z) ∂law m

variable {m : ℕ} {t : ℝ}

theorem positive (t : ℝ) (ht : 0 < t) (x : Vec m) : 0 < pdf t x := by
  unfold pdf coeff
  positivity

theorem pdf_one (x : Vec m) : pdf 1 x = ∏ i, gaussianPDFReal 0 1 (x i) := by
  simp only [pdf,energy,coeff,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,one_pow,inv_one,
    one_mul,div_one,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_sum]
  ring_nf
  rw [Finset.sum_mul]

theorem density (m : ℕ) :
    law m = volume.withDensity (fun x : Vec m => ENNReal.ofReal (pdf 1 x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [pdf_one,gaussianReal_apply_eq_integral 0 one_ne_zero]
  change (∫⁻ x, _ ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi := Integrable.fintype_prod (f := fun _ : Fin m => gaussianPDFReal 0 1)
    (μ := fun i => volume.restrict (s i)) fun _ => (integrable_gaussianPDFReal 0 1).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x =>
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg ..),
    integral_fintype_prod_eq_prod (fun _ : Fin m => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => gaussianPDFReal_nonneg ..))]

theorem energy_smul (t : ℝ) (x : Vec m) : energy (t • x) = t^2 * energy x := by
  simp [energy,mul_pow,Finset.mul_sum]

theorem change_var (ht : 0 < t) (g : Vec m → ℝ) :
    mean g t = ∫ x, pdf t x * g x := by
  rw [mean,density,integral_withDensity_eq_integral_toReal_smul
    (by unfold pdf energy; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (positive 1 zero_lt_one _).le,smul_eq_mul]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec m))
    (fun x => pdf t x * g x) t (hR := ht.le)
  rw [Module.finrank_pi,Fintype.card_fin,smul_eq_mul] at h
  apply mul_left_cancel₀ (show (t^m)⁻¹ ≠ 0 by positivity)
  rw [← h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp [pdf,energy_smul,ht.ne',mul_assoc]

theorem integrable_pdf (m : ℕ) (ht : 0 < t) : Integrable (pdf (m := m) t) := by
  apply Integrable.of_integral_ne_zero
  have h := change_var ht (fun _ : Vec m => 1)
  simpa [mean,law] using h.symm.trans_ne (by simp [mean,law])

end OracleCount.Penalised.Extreme.Fast.PressureGaussian
