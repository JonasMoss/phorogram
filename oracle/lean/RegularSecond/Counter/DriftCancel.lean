module

public import RegularSecond.Counter.DriftProj

/-! # Cancellation of the linear perturbation in the population criterion

Pointwise in the bin residuals a of the smooth reference, b of the perturbed
density and p of its spline fit, the population criterion differs from the
reference by 2b(p-a) − (b-a)². Only the spline perturbation enters linearly.
-/

open MeasureTheory Set Filter Real
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

private theorem cancel (a b p : ℝ) {d : ℝ} (hd : 0 < d) :
    |b ^ 2 + 2 * (b * (p-b)) - a ^ 2| ≤
      d * a ^ 2 + (1 / d + 1) * (p-a) ^ 2 + 2 * (b-a) ^ 2 := by
  have hy : |2 * a * (p-a)| ≤ d * a ^ 2 + 1 / d * (p-a) ^ 2 := by
    rw [abs_le]
    constructor
    · field_simp
      nlinarith [sq_nonneg (d*a+(p-a))]
    · field_simp
      nlinarith [sq_nonneg (d*a-(p-a))]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (p-a+(b-a)), sq_nonneg (p-b), sq_nonneg (b-a)]

variable {f q v w : ℝ → ℝ} {m J : ℕ}

private theorem bias_dev_sq (hf : UnitH1 f v) (hm : 0 < m) :
    bias f (1 / m) 0 = ∫ x, dev m f x ^ 2 ∂unitVol := by
  rw [bias_eq_bins hf hm, ← sum_ucell hm (dev_memLp hm (hf.memLp.restrict _)).integrable_sq]
  refine Finset.sum_congr rfl fun j _ => cell_congr fun x hx => ?_
  rw [dev, av_cell hm hx]
  rfl

/-- A comparison with a smooth reference. All constants are independent of the
number of bins. -/
theorem trend_compare (hf : UnitH1 f v) (hq : UnitH1 q w)
    (hm : 0 < m) (hJ : 0 < J) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    |trend q J n m - (m / n + bias f (1 / m) 0)| ≤ 1 / m ^ 2 *
    (d * slopeEnergy v + (1 / d + 1) * (∫ x, esl f v J (hatCoef J q) x ^ 2 ∂unitVol) +
      2 * ∫ x, (w x - v x)^2 ∂unitVol) := by
  have hu : MemLp f 2 unitVol := hf.memLp.restrict _
  have hr : MemLp q 2 unitVol := hq.memLp.restrict _
  have hv : MemLp v 2 unitVol := hf.slope.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hw : MemLp w 2 unitVol := hq.slope.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  let p := hatProj J q
  have hp : MemLp p 2 unitVol := hatProj_memLp hr
  have ia := (dev_memLp hm hu).integrable_sq
  have ib := (dev_memLp hm hr).integrable_sq
  have iab := (dev_memLp hm (show MemLp (fun x => q x - f x) 2 unitVol from hr.sub hu)).integrable_sq
  have iap := (dev_memLp hm (show MemLp (fun x => p x - f x) 2 unitVol from hp.sub hu)).integrable_sq
  have ibp : Integrable (fun x => dev m q x * dev m (fun y => p y - q y) x) unitVol := (dev_memLp hm hr).integrable_mul
    (dev_memLp hm (show MemLp (fun x => p x - q x) 2 unitVol from hp.sub hr))
  have h := integral_mono_ae
    (((ib.add (ibp.const_mul 2)).sub ia).abs)
    (((ia.const_mul d).add (iap.const_mul (1 / d + 1))).add (iab.const_mul 2)) (by
      filter_upwards [unit_ae] with x hx
      simp only [Pi.add_apply, Pi.sub_apply, dev_sub hm hp hr hx,
        dev_sub hm hp hu hx, dev_sub hm hr hu hx]
      exact cancel (dev m f x) (dev m q x) (dev m p x) hd)
  have hc := (abs_integral_le_integral_abs (μ := unitVol)).trans h
  simp only [Pi.add_apply, Pi.sub_apply] at hc
  erw [integral_sub (ib.add (ibp.const_mul 2)) ia, integral_add ib (ibp.const_mul 2),
    integral_add ((ia.const_mul d).add (iap.const_mul (1 / d + 1))) (iab.const_mul 2),
    integral_add (ia.const_mul d) (iap.const_mul (1 / d + 1))] at hc
  simp only [integral_const_mul] at hc
  rw [trend, bias_dev_sq hf hm, bias_dev_sq hq hm,
    show ∀ x y z t : ℝ, x + y + z - (x + t) = y + z - t by intros; ring]
  refine hc.trans ?_
  have h1 := osc_sq hm (show Prim f v from hf.ftc) hv
  have h2 := osc_sq hm (err_prim hJ (show Prim f v from hf.ftc) hv (hatCoef J q))
    (esl_memLp hJ hv (hatCoef J q))
  rw [← hatProj_eq hr] at h2
  have h3 := osc_sq hm (Prim.sub_prim (show Prim q w from hq.ftc)
    (show Prim f v from hf.ftc) hw hv) (show MemLp (fun x => w x - v x) 2 unitVol from hw.sub hv)
  rw [slopeEnergy, ii_eq, mul_add, mul_add]
  simp only [dev]
  rw [mul_left_comm _ d, mul_left_comm _ (1 / d + 1), mul_left_comm _ (2:ℝ)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hd.le)
    (mul_le_mul_of_nonneg_left h2 (by positivity))) (mul_le_mul_of_nonneg_left h3 (by positivity))

end OracleCount.RegularSecond.Counter
