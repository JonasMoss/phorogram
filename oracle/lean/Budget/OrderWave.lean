module

public import Budget.OrderGain
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic

/-! # A density with infinite Q

`wave` is x^6 (2 + sin(x^(-5))) divided by its integral. It is Lipschitz on [0,1]. Near 0 the
integrand of Q is at least a constant times cos²(x^(-5))/x, up to a bounded term, and
log x - x^5 sin(2 x^(-5))/10 has the derivative 2 cos²(x^(-5))/x - x^4 sin(2 x^(-5))/2. So Q is
infinite. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

/-- x^6 (2 + sin(x^(-5))). -/
def osc (x : ℝ) : ℝ := x^6 * (2 + Real.sin (x^5)⁻¹)

/-- The derivative of `osc` for x ≠ 0. -/
def oscD (x : ℝ) : ℝ := 6*x^5*(2 + Real.sin (x^5)⁻¹) - 5*Real.cos (x^5)⁻¹

theorem inv_five_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y^5)⁻¹) (-(5*x^4)/(x^5)^2) x := by
  have h := (hasDerivAt_pow 5 x).inv (pow_ne_zero 5 hx)
  exact h.congr_deriv (by push_cast; rfl)

theorem osc_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt osc (oscD x) x := by
  have h1 := (hasDerivAt_pow 6 x).mul ((inv_five_deriv hx).sin.const_add 2)
  refine h1.congr_deriv ?_
  rw [oscD]; field_simp; push_cast; ring

theorem osc_two (x : ℝ) : 1 ≤ 2 + Real.sin (x^5)⁻¹ ∧ 2 + Real.sin (x^5)⁻¹ ≤ 3 :=
  ⟨by linarith [Real.neg_one_le_sin (x^5)⁻¹], by linarith [Real.sin_le_one (x^5)⁻¹]⟩

theorem osc_deriv_zero : HasDerivAt osc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun x : ℝ => 3*|x|^5) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ => 3*|x|^5 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  have h2 : slope osc 0 x = x^5 * (2 + Real.sin (x^5)⁻¹) := by
    rw [slope_def_field, osc, osc]; field_simp; ring
  obtain ⟨h3, h4⟩ := osc_two x
  rw [h2, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans h3), mul_comm]
  exact mul_le_mul_of_nonneg_right h4 (by positivity)

theorem osc_diff : Differentiable ℝ osc := fun x => by
  rcases eq_or_ne x 0 with rfl | hx
  · exact osc_deriv_zero.differentiableAt
  · exact (osc_deriv hx).differentiableAt

theorem osc_deriv_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |deriv osc x| ≤ 23 := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [osc_deriv_zero.deriv]; norm_num
  obtain ⟨h3, h4⟩ := osc_two x
  have h5 := pow_le_one₀ hx.1 hx.2 (n := 5)
  have h6 : 0 ≤ x^5 := pow_nonneg hx.1 5
  have h7 := Real.neg_one_le_cos (x^5)⁻¹
  have h8 := Real.cos_le_one (x^5)⁻¹
  have h9 : x^5*(2 + Real.sin (x^5)⁻¹) ≤ 1*3 := mul_le_mul h5 h4 (by linarith) zero_le_one
  have h10 : 0 ≤ x^5*(2 + Real.sin (x^5)⁻¹) := mul_nonneg h6 (by linarith)
  rw [(osc_deriv h0).deriv, oscD, abs_le]
  constructor <;> linarith

theorem osc_nonneg (x : ℝ) : 0 ≤ osc x :=
  mul_nonneg (by positivity) (by linarith [(osc_two x).1])

/-- The integral of `osc`. -/
def oscMass : ℝ := ∫ x in (0:ℝ)..1, osc x

theorem oscMass_pos : 0 < oscMass := by
  have h1 : ∫ x in (0:ℝ)..1, x^6 ≤ oscMass := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_pow 6).intervalIntegrable _ _) (osc_diff.continuous.intervalIntegrable _ _)
      fun x _ => ?_
    exact le_mul_of_one_le_right (by positivity) (osc_two x).1
  rw [integral_pow] at h1
  norm_num at h1
  linarith

/-- The density. -/
def wave (x : ℝ) : ℝ := osc x / oscMass

theorem wave_deriv (x : ℝ) : deriv wave x = deriv osc x / oscMass := deriv_div_const _

theorem wave_h1 : H1Density wave := by
  have hm := oscMass_pos
  refine ⟨?_, ?_, fun x _ => div_nonneg (osc_nonneg x) hm.le, ?_⟩
  · have hl : LipschitzOnWith (Real.toNNReal (23/oscMass)) wave (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_deriv_le
        (fun x _ => (osc_diff x).div_const _) fun x hx => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), wave_deriv,
        Real.norm_eq_abs, abs_div, abs_of_pos hm]
      exact div_le_div_of_nonneg_right (osc_deriv_le hx) hm.le
    exact hl.absolutelyContinuousOnInterval
  · refine (intervalIntegrable_const (c := (23/oscMass)^2)).mono_fun'
      ((measurable_deriv wave).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, wave_deriv, abs_div, abs_of_pos hm]
    have := osc_deriv_le (Ioc_subset_Icc_self hx)
    gcongr
  · simp only [wave]
    rw [intervalIntegral.integral_div]
    exact div_self hm.ne'

/-- The function with a derivative close to 2 cos²(x^(-5))/x. -/
def logWave (x : ℝ) : ℝ := Real.log x - x^5 * Real.sin (2*(x^5)⁻¹) / 10

theorem logWave_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt logWave
    (2*Real.cos (x^5)⁻¹^2/x - x^4*Real.sin (2*(x^5)⁻¹)/2) x := by
  have h1 := (Real.hasDerivAt_log hx).sub
    (((hasDerivAt_pow 5 x).mul ((inv_five_deriv hx).const_mul 2).sin).div_const 10)
  refine h1.congr_deriv ?_
  rw [Real.cos_two_mul]
  field_simp
  push_cast
  ring

/-- The integrand of Q against cos²/x. -/
theorem wave_q {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : 2*Real.cos (x^5)⁻¹^2/x ≤
    4/((1/oscMass)^(2/3:ℝ)*(1/oscMass)^(-(1/6):ℝ)) * qDens wave x + 16 := by
  have hm := oscMass_pos
  have hx0 := hx.1
  set k := (1/oscMass)^(2/3:ℝ)*(1/oscMass)^(-(1/6):ℝ)
  have hk : 0 < k := by positivity
  have hq0 := qDens_nonneg (wave_h1.nonneg x (Ioc_subset_Icc_self hx))
  obtain ⟨s1, s2⟩ := osc_two x
  set C := |Real.cos (x^5)⁻¹| with hC
  have hC0 : 0 ≤ C := abs_nonneg _
  have hC1 : C ≤ 1 := Real.abs_cos_le_one _
  have hsq : Real.cos (x^5)⁻¹^2 = C^2 := (sq_abs _).symm
  have hx5 : 0 < x^5 := by positivity
  rw [hsq]
  rcases le_total C (8*x^5) with h1 | h1
  · -- the cosine is small
    have h2 : 2*C^2/x ≤ 16 := by
      rw [div_le_iff₀ hx0]
      have h3 : x^5 ≤ x := by
        simpa using pow_le_pow_of_le_one hx0.le hx.2 (show 1 ≤ 5 by norm_num)
      nlinarith
    have : 0 ≤ 4/k * qDens wave x := by positivity
    linarith
  · -- the derivative is at least the cosine
    have h2 : C ≤ |oscD x| := by
      have h3 : 5*C ≤ |oscD x| + 18*x^5 := by
        have h4 : 5*Real.cos (x^5)⁻¹ = 6*x^5*(2 + Real.sin (x^5)⁻¹) - oscD x := by
          rw [oscD]; ring
        have h5 : 5*C = |6*x^5*(2 + Real.sin (x^5)⁻¹) - oscD x| := by
          rw [← h4, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5)]
        rw [h5]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ 6*x^5*(2 + Real.sin (x^5)⁻¹))]
        nlinarith
      linarith
    have h3 : C^2 ≤ |oscD x|^(2/3:ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow hC0 h2 (by norm_num))
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' hC0 hC1 (by norm_num) (by norm_num)
    have ho : 0 < osc x := mul_pos (by positivity) (by linarith)
    have h4 : 1/(2*x) ≤ osc x^(-(1/6):ℝ) := by
      have h5 : osc x ≤ (2*x)^6 := by
        rw [osc, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (s2.trans (by norm_num)) (by positivity)
      have h6 := Real.rpow_le_rpow_of_nonpos ho h5 (show (-(1/6):ℝ) ≤ 0 by norm_num)
      refine le_of_eq_of_le ?_ h6
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_neg_one]
    have h5 : qDens wave x = k * (|oscD x|^(2/3:ℝ) * osc x^(-(1/6):ℝ)) := by
      rw [qDens, wave_deriv, (osc_deriv hx0.ne').deriv, wave, abs_div, abs_of_pos hm,
        div_eq_mul_one_div |oscD x|, div_eq_mul_one_div (osc x),
        Real.mul_rpow (abs_nonneg _) (by positivity), Real.mul_rpow ho.le (by positivity)]
      ring
    have h6 := mul_le_mul h3 h4 (by positivity) (by positivity)
    rw [h5]
    have h7 : 4/k*(k*(|oscD x|^(2/3:ℝ) * osc x^(-(1/6):ℝ))) =
        4*(|oscD x|^(2/3:ℝ) * osc x^(-(1/6):ℝ)) := by field_simp
    have h8 : 2*C^2/x = 4*(C^2*(1/(2*x))) := by field_simp; ring
    rw [h7, h8]
    linarith

/-- **Q can be infinite** for a density in H¹[0,1]. -/
theorem wave_top : budgetQ wave = ⊤ := by
  by_contra hQ
  rw [budgetQ_eq wave_h1] at hQ
  set κ := 4/((1/oscMass)^(2/3:ℝ)*(1/oscMass)^(-(1/6):ℝ))
  have hκ : 0 < κ := by have := oscMass_pos; positivity
  have hq0 : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ qDens wave x := fun x hx =>
    qDens_nonneg (wave_h1.nonneg x (Ioc_subset_Icc_self hx))
  have hme : AEMeasurable (qDens wave) (volume.restrict (Ioc 0 1)) :=
    ((continuous_abs.measurable.comp (measurable_deriv wave)).pow_const _ |>.mul
      ((osc_diff.continuous.measurable.div_const _).pow_const _)).aemeasurable
  have hint : IntervalIntegrable (qDens wave) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ⟨hme.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioc).mono hq0)]
    exact lt_top_iff_ne_top.mpr hQ
  have hset : uIcc (0:ℝ) 1 \ {0} = Ioc 0 1 := by
    rw [uIcc_of_le zero_le_one, Icc_sdiff_left]
  refine not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_within_sdiff_singleton
    (f := logWave) (g := fun x => κ * qDens wave x + 17) (zero_ne_one (α := ℝ)) left_mem_uIcc
    ?_ ?_ ?_ ((hint.const_mul κ).add intervalIntegrable_const)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (logWave_deriv (show x ≠ 0 from hx.2)).differentiableAt
  · refine tendsto_abs_atBot_atTop.comp ?_
    have h1 : Tendsto (fun x : ℝ => Real.log x + 1/10) (𝓝[uIcc 0 1 \ {0}] 0) atBot :=
      tendsto_atBot_add_const_right _ _
        (Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun x hx => hx.2))
    refine tendsto_atBot_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hset] at hx
    have h2 := pow_le_one₀ hx.1.le hx.2 (n := 5)
    have h3 : 0 ≤ x^5 := pow_nonneg hx.1.le 5
    have h4 := Real.neg_one_le_sin (2*(x^5)⁻¹)
    rw [logWave]
    nlinarith
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hset] at hx
    have h1 := wave_q hx
    have h2 := pow_le_one₀ hx.1.le hx.2 (n := 4)
    have h3 : 0 ≤ x^4 := pow_nonneg hx.1.le 4
    have h4 := Real.neg_one_le_sin (2*(x^5)⁻¹)
    have h5 := Real.sin_le_one (2*(x^5)⁻¹)
    have h6 : 0 ≤ 2*Real.cos (x^5)⁻¹^2/x := div_nonneg (by positivity) hx.1.le
    have h7 : 0 ≤ κ * qDens wave x + 17 := by have := hq0 x hx; positivity
    rw [(logWave_deriv hx.1.ne').deriv, one_mul, Real.norm_eq_abs, Real.norm_of_nonneg h7, abs_le]
    constructor <;> nlinarith

/-- Such a density exists. -/
theorem exists_budgetQ_top : ∃ f : ℝ → ℝ, H1Density f ∧ budgetQ f = ⊤ := ⟨wave, wave_h1, wave_top⟩

end OracleCount.Budget
