module
public import Penalised.FastScanLocal
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The coefficient from two radial Brownian motions. A Laplace transform
computes the inverse-square moment without a choice of polar coordinates. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanRadial
open MeasureTheory ProbabilityTheory Set Real ScanBlocks Filter Topology
open scoped NNReal

abbrev Triple := ℝ × ℝ × ℝ
abbrev normal := gaussianReal 0 1
abbrev normal3 := normal.prod (normal.prod normal)
def sq (v : Triple) := v.1^2 + v.2.1^2 + v.2.2^2
def radius (v : Triple) := √(sq v)

theorem positive_sq : ∀ᵐ v ∂normal3, 0 < sq v := by
  have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ x ∂normal, x ≠ 0 := by simp [ae_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with v hv
  unfold sq
  have : 0 < v.1^2 := sq_pos_of_ne_zero hv
  positivity

private def tilt (s x : ℝ) := exp (-((s-1)/2) * x^2)
def laplace (s : ℝ) (v : Triple) := exp (-((s-1)/2) * sq v)

private theorem tilt_integral {s : ℝ} (hs : 0 < s) :
    (∫ x, tilt s x ∂normal) = (√s)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h (x : ℝ) : gaussianPDFReal 0 1 x • tilt s x =
      (√(2*π))⁻¹ * exp (-(s/2)*x^2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one,sub_zero,smul_eq_mul,
      tilt,mul_assoc,← exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul,integral_gaussian,show π/(s/2) = (2*π)/s by ring,
    Real.sqrt_div (by positivity)]
  have hp : 0 < √(2*π) := by positivity
  field_simp

theorem laplace_integral {s : ℝ} (hs : 0 < s) :
    (∫ v, laplace s v ∂normal3) = s ^ (-(3:ℝ)/2) := by
  have he (v : Triple) : laplace s v = tilt s v.1 * (tilt s v.2.1 * tilt s v.2.2) := by
    unfold laplace sq tilt
    rw [← exp_add,← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_prod_mul (tilt s) (fun v : ℝ × ℝ => tilt s v.1 * tilt s v.2),
    integral_prod_mul,tilt_integral hs,Real.sqrt_eq_rpow,← mul_assoc,← pow_two,
    ← pow_succ,inv_pow,← Real.rpow_mul_natCast hs.le,← Real.rpow_neg hs.le]
  congr 1
  norm_num

theorem transform_integral {v : Triple} (hv : 0 < sq v) :
    (∫ s in Ioi (1:ℝ), laplace s v) = 2 / sq v := by
  have he (s : ℝ) : laplace s v = exp (sq v/2) * exp (-(sq v/2)*s) := by
    unfold laplace
    rw [← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith),mul_one,exp_neg]
  have hp := exp_pos (sq v/2)
  field_simp

theorem radial_integral {v : Triple} (hv : 0 < sq v) {c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (0:ℝ), rare (c * (√t * radius v))) = (8/c^2) / sq v := by
  have hp := sqrt_pos.mpr hv
  have he (t : ℝ) : rare (c*(√t * radius v)) = exp (-(c*√(sq v)/2)*t^(1/2:ℝ)) := by
    unfold rare radius
    rw [Real.sqrt_eq_rpow t]
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_neg_mul_rpow (by norm_num) (by positivity),
    show (-1:ℝ)/(1/2) = -(↑(2:ℕ) : ℝ) by norm_num,
    show (1:ℝ)/(1/2) = (↑(2:ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_natCast,Real.Gamma_nat_eq_factorial,
    div_pow,mul_pow,sq_sqrt hv.le]
  norm_num [Nat.factorial]
  field_simp
  ring


private theorem positive_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α → β → ℝ}
    (hm : Measurable (Function.uncurry f)) (hp : ∀ x y, 0 ≤ f x y)
    (hi : ∀ᵐ x ∂μ, (∫ y, f x y ∂ν) ≠ 0)
    (hj : (∫ x, ∫ y, f x y ∂ν ∂μ) ≠ 0) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hp _ _)]
  constructor
  · filter_upwards [hi] with x hx
    exact of_not_not fun hn => hx (integral_undef hn)
  exact of_not_not fun hn => hj (integral_undef hn)

theorem inverse_square :
    (∫ v, 1 / sq v ∂normal3) = 1 := by
  have hi : (∫ s in Ioi (1:ℝ), ∫ v, laplace s v ∂normal3) = 2 := by
    refine (setIntegral_congr_fun measurableSet_Ioi
      (g := fun s => s ^ (-(3:ℝ)/2)) fun s hs =>
        laplace_integral (zero_lt_one.trans hs)).trans ?_
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  have he := positive_swap (f := laplace) (μ := volume.restrict (Ioi 1)) (ν := normal3)
    (by unfold Function.uncurry laplace sq; fun_prop)
    (fun _ _ => (exp_pos _).le)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs' := zero_lt_one.trans hs
        rw [laplace_integral hs']
        positivity)
    (by rw [hi]; norm_num)
  have he' : (∫ v, ∫ s in Ioi (1:ℝ), laplace s v ∂volume ∂normal3) =
      2 * ∫ v, 1 / sq v ∂normal3 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [positive_sq] with v hv
    rw [transform_integral hv]
    ring
  linarith

/-- The mean occupation integral on a single side of the minimum,
using the Euclidean length of three independent normal coordinates at time t. -/
theorem one_side {c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (0:ℝ), ∫ v, rare (c*(√t * radius v)) ∂normal3) = 8/c^2 := by
  let f := fun (v : Triple) (t : ℝ) => rare (c*(√t * radius v))
  have hi : (∫ v, ∫ t in Ioi (0:ℝ), f v t ∂volume ∂normal3) = 8/c^2 := by
    calc
      _ = (8/c^2) * ∫ v, 1/sq v ∂normal3 := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [positive_sq] with v hv
        unfold f
        rw [radial_integral hv hc]
        ring
      _ = _ := by rw [inverse_square,mul_one]
  have he := positive_swap (μ := normal3) (ν := volume.restrict (Ioi 0)) (f := f)
    (by unfold Function.uncurry f rare radius sq; fun_prop)
    (fun _ _ => (exp_pos _).le)
    (by filter_upwards [positive_sq] with v hv
        unfold f
        rw [radial_integral hv hc]
        positivity)
    (by rw [hi];positivity)
  exact he.symm.trans hi

theorem both_sides {c : ℝ} (hc : 0 < c) :
    2 * cStar * (∫ t in Ioi (0:ℝ), ∫ v, rare (c*(√t * radius v)) ∂normal3) =
      16*cStar/c^2 := by
  rw [one_side hc]
  ring

theorem mark_coefficient {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : a^2*r^3 = 6) :
    2 * cStar * (∫ t in Ioi (0:ℝ), ∫ v, rare (2*a*r*(√t * radius v)) ∂normal3) =
      r/(3*√(2*π)) := by
  rw [both_sides (by positivity)]
  unfold cStar
  field_simp
  linarith

end OracleCount.Penalised.Extreme.Fast.ScanRadial
