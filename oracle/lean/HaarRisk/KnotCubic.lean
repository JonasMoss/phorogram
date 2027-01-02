module

public import HaarRisk.KnotBase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! The one-coordinate lower bound for (5) of `oracle/notes/knot-stein.md`.
The proof uses a polynomial times the tilted normal density, vanishing
at both ends of the interval where the split is omitted. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot
open Real MeasureTheory ProbabilityTheory Set

private def shortfall (μ s z : ℝ) := (s^2 - (μ+z)^2)/2

private def weight (μ s z : ℝ) :=
  gaussianPDFReal 0 1 z * exp (-(shortfall μ s z))

private def omitted (μ s b z : ℝ) :=
  weight μ s z * (μ^2 * shortfall μ s z - b^2 * (μ^2-1))

private lemma shortfall_nonneg {μ s z : ℝ} (hz : z ∈ Icc (-s-μ) (s-μ)) :
    0 ≤ shortfall μ s z := by
  exact div_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith [hz.1]) (by linarith [hz.2]))) (by norm_num)

private lemma weight_continuous (μ s : ℝ) : Continuous (weight μ s) := by
  unfold weight shortfall gaussianPDFReal
  fun_prop

private lemma omitted_continuous (μ s b : ℝ) : Continuous (omitted μ s b) := by
  unfold omitted
  have := weight_continuous μ s
  unfold shortfall
  fun_prop

private lemma weight_deriv (μ s z : ℝ) :
    HasDerivAt (weight μ s) (μ * weight μ s z) z := by
  have he : weight μ s = fun y => (√(2 * π))⁻¹ * exp (μ*y + (μ^2-s^2)/2) := by
    ext y
    simp only [weight, shortfall, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
      mul_assoc, ← exp_add]
    ring_nf
  rw [he]
  convert ((((hasDerivAt_id' z).const_mul μ).add_const ((μ^2-s^2)/2)).exp).const_mul
    (√(2 * π))⁻¹ using 1
  ring

private lemma cubic_factor {x h b : ℝ} (hh : 1 ≤ h) (hb : 0 < b)
    (hb' : b ≤ 1/16) (hx : b*h ≤ x) :
    b^2 * (h-1) * (3+x) ≤ x^2 := by
  have hh' : 0 ≤ h-1 := sub_nonneg.mpr hh
  have hm : b * (h-1) ≤ (1/4) * (h-1) :=
    mul_le_mul_of_nonneg_right (by linarith) hh'
  have h1 : (h-1) * (3+b*h) ≤ h^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ h by linarith),
      sq_nonneg (6*h-11)]
  have h2 : 0 ≤ x+b*h-b^2*(h-1) := by
    nlinarith only [hx, hb, mul_le_mul_of_nonneg_left hm hb.le,
      mul_pos hb (show 0 < h by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) h2, mul_le_mul_of_nonneg_left h1 (sq_nonneg b)]

/-- For a wide omission interval the integral there is nonnegative on its own.
Subtract a derivative with integral zero. Its residual is the tilted weight times
the shortfall times the nonnegative factor bounded in `cubic_factor`. -/
private lemma wide_nonneg (μ s b : ℝ) (hh : 1 ≤ μ^2) (hs : 0 < s)
    (hb : 0 < b) (hb' : b ≤ 1/16) (hwide : b*|μ| ≤ s) :
    0 ≤ ∫ z in (-s-μ)..(s-μ), omitted μ s b z := by
  let A := b^2 * (μ^2-1) / s^2
  let F := fun z => A * (μ+z) * shortfall μ s z * weight μ s z
  let D := fun z => weight μ s z *
    (A * (3 + μ*(μ+z)) * shortfall μ s z - A*s^2)
  have hderiv (z : ℝ) : HasDerivAt F (D z) z := by
    have hy := (hasDerivAt_id' z).const_add μ
    have hg := (((hy.pow 2).const_sub (s^2)).div_const 2)
    unfold F D shortfall
    convert (((hy.const_mul A).mul hg).mul (weight_deriv μ s z)) using 1
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have hd : Continuous D := by
    have := weight_continuous μ s
    unfold D shortfall
    fun_prop
  have he : (∫ z in (-s-μ)..(s-μ), D z) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hderiv z)
      (hd.intervalIntegrable _ _)]
    unfold F shortfall
    ring
  rw [← he]
  refine intervalIntegral.integral_mono_on (by linarith) (hd.intervalIntegrable _ _)
    ((omitted_continuous μ s b).intervalIntegrable _ _) ?_
  intro z hz
  have hy : |μ+z| ≤ s := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hh' : b * μ^2 ≤ |μ| * s := by
    rw [← sq_abs μ]
    nlinarith only [mul_le_mul_of_nonneg_left hwide (abs_nonneg μ)]
  have hA : A * (3 + μ*(μ+z)) ≤ μ^2 := by
    unfold A
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < s^2)]
    have hmul : μ*(μ+z) ≤ |μ| * s := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg μ)
    have hB := cubic_factor hh hb hb' hh'
    rw [mul_pow, sq_abs] at hB
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hmul _)
      (mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hh))) hB
  have hAs : A*s^2 = b^2*(μ^2-1) := div_mul_cancel₀ _ (by positivity)
  unfold D omitted
  rw [hAs]
  apply mul_le_mul_of_nonneg_left
  · exact sub_le_sub (mul_le_mul_of_nonneg_right hA (shortfall_nonneg hz)) le_rfl
  · exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (exp_pos _).le

/-- Inside a narrow omission interval, the standard normal density
decays fast enough to compensate the cubic power of the signal. -/
private lemma narrow_pdf (μ z : ℝ) (hz : |μ+z| ≤ |μ|/16) :
    gaussianPDFReal 0 1 z * |μ|^3 ≤ 2 := by
  have hμ : 15 * |μ| / 16 ≤ |z| := by
    have ha := abs_add_le (μ+z) (-z)
    rw [add_neg_cancel_right, abs_neg] at ha
    linarith
  have hx : 3 * (|μ|^2/8) ≤ z^2/2 := by
    have := pow_le_pow_left₀ (by positivity) hμ 2
    rw [sq_abs z] at this
    nlinarith only [this, sq_nonneg |μ|]
  have he : 2 * |μ| / 3 ≤ exp (|μ|^2/8) := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith only [sq_nonneg (|μ| - 8/3)]
  have he' := pow_le_pow_left₀ (by positivity) he 3
  rw [← exp_natCast_mul] at he'
  push_cast at he'
  have hr : |μ|^3 ≤ 4 * exp (z^2/2) := by
    nlinarith only [he'.trans (exp_le_exp.mpr hx), pow_nonneg (abs_nonneg μ) 3]
  have hp : 2 ≤ √(2 * π) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_three])
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div, exp_neg]
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  nlinarith only [hr, mul_le_mul_of_nonneg_left hp (exp_pos (z^2/2)).le]

/-- If the omission interval is narrow, bound its loss relative to the
constant allowance by a uniform density estimate times its length. -/
private lemma narrow_bound (μ s b : ℝ) (hh : 1 < μ^2) (hs : 0 < s)
    (hb : 0 < b) (hb' : b ≤ 1/16) (hn : s < b*|μ|) :
    0 ≤ 8*b^3 + ∫ z in (-s-μ)..(s-μ),
      omitted μ s b z - gaussianPDFReal 0 1 z * (8*b^3) := by
  have hμ : 0 < |μ| := pos_of_mul_pos_right (hs.trans hn) hb.le
  have hcont : Continuous (fun z => omitted μ s b z - gaussianPDFReal 0 1 z * (8*b^3)) := by
    apply (omitted_continuous μ s b).sub
    unfold gaussianPDFReal
    fun_prop
  have hpt (z : ℝ) (hz : z ∈ Icc (-s-μ) (s-μ)) :
      -(4*b^2) / |μ| ≤ omitted μ s b z - gaussianPDFReal 0 1 z * (8*b^3) := by
    have hy : |μ+z| ≤ s := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hp := narrow_pdf μ z (hy.trans <| hn.le.trans <| by
      nlinarith only [mul_le_mul_of_nonneg_right hb' hμ.le])
    have ht : 0 ≤ shortfall μ s z := shortfall_nonneg hz
    have he : exp (-shortfall μ s z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hg : - (2 * b^2 * μ^2) ≤ exp (-shortfall μ s z) *
        (μ^2 * shortfall μ s z - b^2 * (μ^2-1)) - 8*b^3 := by
      have h1 := mul_nonneg (exp_pos (-shortfall μ s z)).le (mul_nonneg (sq_nonneg μ) ht)
      have h2 := mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg b)
        (sub_nonneg.mpr hh.le))
      nlinarith only [h1, h2, mul_le_mul_of_nonneg_right hb' (sq_nonneg b),
        mul_le_mul_of_nonneg_right hh.le (sq_nonneg b), sq_nonneg b]
    unfold omitted weight
    rw [mul_assoc, ← mul_sub]
    apply le_trans _ (mul_le_mul_of_nonneg_left hg (gaussianPDFReal_nonneg _ _ _))
    rw [div_le_iff₀ hμ]
    have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg b)
    rw [pow_succ |μ| 2, sq_abs] at hp'
    nlinarith only [hp']
  have hlo := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -s-μ ≤ s-μ)
    (intervalIntegrable_const) (hcont.intervalIntegrable _ _) hpt
  refine le_trans ?_ (add_le_add_right hlo (8*b^3))
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hn.le (sq_nonneg b)]

private lemma integral_cost (μ s b : ℝ) (hs : 0 < s) :
    (∫ z : ℝ, (if s^2 ≤ (μ+z)^2 then 8*b^3 else Real.exp (-(gap μ (s^2) z)) *
      (μ^2 * gap μ (s^2) z - b^2 * (μ^2-1))) ∂gaussianReal 0 1) =
    8*b^3 + ∫ z in (-s-μ)..(s-μ), omitted μ s b z - gaussianPDFReal 0 1 z * (8*b^3) := by
  let f := fun z => omitted μ s b z - gaussianPDFReal 0 1 z * (8*b^3)
  have hcont : Continuous f := by
    apply (omitted_continuous μ s b).sub
    unfold gaussianPDFReal
    fun_prop
  have hi : Integrable ((Ioo (-s-μ) (s-μ)).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (z : ℝ) : gaussianPDFReal 0 1 z •
      (if s^2 ≤ (μ+z)^2 then 8*b^3 else Real.exp (-(gap μ (s^2) z)) *
        (μ^2 * gap μ (s^2) z - b^2 * (μ^2-1))) =
      gaussianPDFReal 0 1 z * (8*b^3) + (Ioo (-s-μ) (s-μ)).indicator f z := by
    have hiff : z ∈ Ioo (-s-μ) (s-μ) ↔ (μ+z)^2 < s^2 := by
      rw [sq_lt_sq, abs_of_pos hs, abs_lt, mem_Ioo]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [smul_eq_mul]
    split_ifs with h
    · rw [indicator_of_notMem (mt hiff.mp (not_lt.mpr h)) f, add_zero]
    have hlt := lt_of_not_ge h
    rw [indicator_of_mem (hiff.mpr hlt) f]
    unfold f omitted weight gap shortfall
    rw [max_eq_right (by linarith : 0 ≤ (s^2 - (μ+z)^2)/2)]
    ring
  simp_rw [he]
  rw [integral_add ((integrable_gaussianPDFReal 0 1).mul_const _) hi, integral_mul_const,
    integral_gaussianPDFReal_eq_one _ one_ne_zero, one_mul, integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le (by linarith : -s-μ ≤ s-μ), integral_Ioc_eq_integral_Ioo]

/-- A potential loss when a coordinate misses the winning score is
paid by a cubic allowance on the probability of inclusion. -/
theorem scalar_cubic (μ t b : ℝ) (hb : 0 < b) (hb' : b ≤ 1/16) :
    0 ≤ ∫ z : ℝ, (if t ≤ (μ+z)^2 then 8*b^3 else Real.exp (-(gap μ t z)) *
      (μ^2 * gap μ t z - b^2 * (μ^2-1))) ∂gaussianReal 0 1 := by
  by_cases hh : μ^2 ≤ 1
  · apply integral_nonneg
    intro z
    simp only [Pi.zero_apply]
    split_ifs
    · positivity
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (sub_nonpos.mpr hh))
      (mul_nonneg (sq_nonneg μ) (le_max_left _ _))))
  by_cases ht : t ≤ 0
  · apply integral_nonneg
    intro z
    simp only [Pi.zero_apply, ite_eq_left (ht.trans (sq_nonneg (μ+z)))]
    positivity
  have hs : 0 < √t := sqrt_pos.mpr (lt_of_not_ge ht)
  rw [← sq_sqrt (lt_of_not_ge ht).le, integral_cost μ _ b hs]
  rcases lt_or_ge (√t) (b * |μ|) with hn | hw
  · exact narrow_bound μ _ b (lt_of_not_ge hh) hs hb hb' hn
  have hφ : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hφb : Continuous (fun z => gaussianPDFReal 0 1 z * (8*b^3)) :=
    hφ.mul continuous_const
  rw [intervalIntegral.integral_sub ((omitted_continuous μ (√t) b).intervalIntegrable _ _)
    (hφb.intervalIntegrable _ _), intervalIntegral.integral_mul_const]
  have hf : (∫ z in (-√t-μ)..(√t-μ), gaussianPDFReal 0 1 z) ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by linarith : -√t-μ ≤ √t-μ)]
    apply le_trans (setIntegral_le_integral (integrable_gaussianPDFReal _ _)
      (ae_of_all _ (gaussianPDFReal_nonneg _ _)))
    exact (integral_gaussianPDFReal_eq_one _ one_ne_zero).le
  linarith only [mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ 8*b^3),
    wide_nonneg μ _ b (lt_of_not_ge hh).le hs hb hb' hw]

end OracleCount.Knot
