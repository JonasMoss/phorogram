module

public import TameBins.Goals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Tails and the Rayleigh law

`layer`: the mean of `g Z` for a nonnegative variable `Z` is an integral of `g'` against the tail of
`Z`. So convergence of the tails gives convergence of the characteristic functions and of the
moments at the same time. The tail of the Rayleigh law is `e^(-x²/2)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem linear_integral (z C : ℝ) :
    ∫ x in (0:ℝ)..z, C * (1 + x) = C * (z + z^2/2) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by simp) (by simp)]
  simp

/-- **The mean as an integral over the tail.** -/
theorem layer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) (h0 : ∀ᵐ w ∂P, 0 ≤ Z w) (h2 : Integrable (fun w => Z w ^ 2) P)
    {g g' : ℝ → E} (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') {C : ℝ}
    (hC : ∀ x, 0 ≤ x → ‖g' x‖ ≤ C * (1 + x)) :
    ∫ w, g (Z w) ∂P = g 0 + ∫ x in Ioi (0:ℝ), P.real {w | x < Z w} • g' x := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  let F (w : Ω) (x : ℝ) : E := (Iio (Z w)).indicator g' x
  have hS : MeasurableSet {p : Ω × ℝ | p.2 < Z p.1} :=
    measurableSet_lt measurable_snd (hZ.comp measurable_fst)
  have hFe : Function.uncurry F = {p : Ω × ℝ | p.2 < Z p.1}.indicator fun p => g' p.2 := by
    funext ⟨w, x⟩
    simp only [Function.uncurry, F, indicator, mem_Iio, mem_ofPred_eq]
  have hFm : AEStronglyMeasurable (Function.uncurry F) (P.prod (volume.restrict (Ioi 0))) := by
    rw [hFe]
    have h : StronglyMeasurable fun p : Ω × ℝ => g' p.2 :=
      hc.stronglyMeasurable.comp_measurable measurable_snd
    exact (h.indicator hS).aestronglyMeasurable
  have hon {w : Ω} (hw : 0 ≤ Z w) (G : ℝ → ℝ) (hG : ContinuousOn G (Icc 0 (Z w))) :
      IntegrableOn ((Iio (Z w)).indicator G) (Ioi 0) ∧
        ∫ x in Ioi (0:ℝ), (Iio (Z w)).indicator G x = ∫ x in (0:ℝ)..Z w, G x := by
    constructor
    · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
      exact (hG.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hw]
  have hpt {w : Ω} (hw : 0 ≤ Z w) : IntegrableOn (F w) (Ioi 0) ∧
      ∫ x in Ioi (0:ℝ), F w x = g (Z w) - g 0 := by
    constructor
    · change IntegrableOn ((Iio (Z w)).indicator g') (Ioi 0)
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
      exact (hc.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · change ∫ x in Ioi (0:ℝ), (Iio (Z w)).indicator g' x = _
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hw,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
          (hc.intervalIntegrable _ _)]
  have h1 : Integrable Z P :=
    ((integrable_const (1:ℝ)).add h2).mono' hZ.aestronglyMeasurable (ae_of_all _ fun w => by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith)
  have hFi : Integrable (Function.uncurry F) (P.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hFm).mpr ⟨h0.mono fun w hw => (hpt hw).1, ?_⟩
    refine ((h1.add (h2.div_const 2)).const_mul C).mono'
      (hFm.norm.integral_prod_right') (h0.mono fun w hw => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have a1 := hon hw (fun x => C*(1+x)) (by fun_prop)
    change ∫ x in Ioi (0:ℝ), ‖(Iio (Z w)).indicator g' x‖ ≤ C*(Z w + Z w ^ 2 / 2)
    rw [← linear_integral, ← a1.2]
    refine setIntegral_mono_on (hpt hw).1.norm a1.1 measurableSet_Ioi fun x hx => ?_
    by_cases h : x ∈ Iio (Z w)
    · rw [indicator_of_mem h, indicator_of_mem h]; exact hC x (le_of_lt hx)
    · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
  have hsw := integral_integral_swap hFi
  have hL : ∫ w, (∫ x in Ioi (0:ℝ), F w x) ∂P = ∫ w, g (Z w) ∂P - g 0 := by
    have hi : Integrable (fun w => ∫ x in Ioi (0:ℝ), F w x) P := hFi.integral_prod_left
    have e : (fun w => ∫ x in Ioi (0:ℝ), F w x) =ᵐ[P] fun w => g (Z w) - g 0 :=
      h0.mono fun w hw => (hpt hw).2
    have hg1 : Integrable (fun w => g (Z w)) P := by
      exact ((hi.congr e).add (integrable_const (g 0))).congr (ae_of_all _ fun w => by simp)
    rw [integral_congr_ae e, integral_sub hg1 (integrable_const _)]
    simp
  rw [hL] at hsw
  rw [← sub_eq_iff_eq_add', hsw]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : (fun w => F w x) = {w | x < Z w}.indicator fun _ => g' x := by
    funext w; simp only [F, indicator, mem_Iio, mem_ofPred_eq]
  simp only
  rw [e, integral_indicator_const _ (measurableSet_lt measurable_const hZ)]

/-! ### The Rayleigh law -/

theorem ray_deriv (x : ℝ) :
    HasDerivAt (fun x => -Real.exp (-(x^2/2))) (x * Real.exp (-(x^2/2))) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x^2/2)) (-x) x :=
    (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by norm_num)
  exact h1.exp.neg.congr_deriv (by ring)

theorem ray_lim : Tendsto (fun x : ℝ => -Real.exp (-(x^2/2))) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).neg

theorem rayleigh_Ioi {x : ℝ} (hx : 0 ≤ x) :
    rayleigh (Ioi x) = ENNReal.ofReal (Real.exp (-(x^2/2))) := by
  have hpos : ∀ y ∈ Ioi x, 0 ≤ y * Real.exp (-(y^2/2)) := fun y hy =>
    mul_nonneg (hx.trans (le_of_lt hy)) (Real.exp_pos _).le
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ => ray_deriv y) hpos ray_lim
  have h2 := integrableOn_Ioi_deriv_of_nonneg' (fun y _ => ray_deriv y) hpos ray_lim
  rw [rayleigh, withDensity_apply _ measurableSet_Ioi, setLIntegral_congr_fun measurableSet_Ioi
    (g := fun y => ENNReal.ofReal (y * Real.exp (-(y^2/2))))
    (fun y hy => by simp only [ite_eq_left (hx.trans_lt hy)]),
    ← ofReal_integral_eq_lintegral_ofReal h2
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpos)), h1]
  congr 1; ring

theorem rayleigh_Iic : rayleigh (Iic 0) = 0 := by
  rw [rayleigh, withDensity_apply _ measurableSet_Iic, setLIntegral_congr_fun measurableSet_Iic
    (g := fun _ => 0) (fun y hy => by simp [not_lt.mpr (mem_Iic.mp hy)])]
  simp

instance rayleigh_prob : IsProbabilityMeasure rayleigh := by
  constructor
  rw [← Iic_union_Ioi (a := (0:ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    rayleigh_Iic, rayleigh_Ioi le_rfl]
  simp

theorem rayleigh_pos : ∀ᵐ z ∂rayleigh, 0 ≤ z := by
  rw [ae_iff]
  exact measure_mono_null (fun z hz => le_of_lt (not_le.mp hz)) rayleigh_Iic

theorem rayleigh_tail {x : ℝ} (hx : 0 ≤ x) :
    rayleigh.real {z | x < z} = Real.exp (-(x^2/2)) := by
  rw [measureReal_def, show {z | x < z} = Ioi x from rfl, rayleigh_Ioi hx,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem rayleigh_sq : Integrable (fun z => z^2) rayleigh := by
  have hm : Measurable fun x : ℝ => if 0 < x then x * Real.exp (-(x ^ 2 / 2)) else 0 :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  rw [rayleigh, integrable_withDensity_iff hm.ennreal_ofReal (ae_of_all _ fun _ => by simp)]
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := 3) (by norm_num)
  refine h.norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have e : (x:ℝ)^(3:ℝ) = x^3 := by exact_mod_cast Real.rpow_natCast x 3
  rw [e]
  split_ifs with hx
  · rw [ENNReal.toReal_ofReal (by positivity)]
    refine le_of_eq ?_
    congr 1
    rw [show -(1/2 : ℝ)*x^2 = -(x^2/2) by ring]; ring
  · simp only [ENNReal.ofReal_zero, ENNReal.toReal_zero, mul_zero, norm_zero]
    positivity

/-- The mean of a function of a multiple of a Rayleigh variable. -/
theorem rayleigh_layer {p : ℝ} (hp : 0 < p) {g g' : ℝ → E} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') {C : ℝ} (hC : ∀ x, 0 ≤ x → ‖g' x‖ ≤ C * (1 + x)) :
    ∫ z, g (√p * z) ∂rayleigh = g 0 + ∫ x in Ioi (0:ℝ), Real.exp (-(x^2/(2*p))) • g' x := by
  have hs := Real.sqrt_pos.mpr hp
  rw [layer (Z := fun z => √p * z) (by fun_prop)
    (rayleigh_pos.mono fun z hz => mul_nonneg hs.le hz) (by
      simp only [mul_pow]; exact rayleigh_sq.const_mul _) hg hc hC]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have e : {w | x < √p * w} = {w | x/√p < w} := by
    ext w; simp only [mem_ofPred_eq, div_lt_iff₀ hs, mul_comm]
  rw [e, rayleigh_tail (by positivity), div_pow, Real.sq_sqrt hp.le, div_div, mul_comm p]

end TameBins.FlatPiece
