module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

@[expose] public section

/-! # The exponential moment of a clipped cost

For a nonnegative W the bound E exp(-θW) ≤ exp(-θ EW + θ² EW²/2) costs only a second moment.
For a clipped cost the second moment is controlled by the mean, with a factor that does not
depend on the clipping level. This is what gives the order √r. -/

open MeasureTheory Real
noncomputable section
namespace OracleCount.Information
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exp_neg_quad {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2/2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have h3 : 1 ≤ (1 - x + x^2/2) * (1 + x + x^2/2) := by nlinarith [sq_nonneg (x^2)]
  have h4 : 0 < 1 - x + x^2/2 := by nlinarith [sq_nonneg (x-1)]
  have h5 := exp_pos (-x)
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h1 h4.le, mul_lt_mul_of_pos_right h (exp_pos x)]

theorem laplace_quad {W : Ω → ℝ} (hW : Integrable W μ) (hW2 : Integrable (fun x => W x^2) μ)
    (h0 : ∀ x, 0 ≤ W x) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, exp (-(s * W x)) ∂μ ≤ exp (-(s * ∫ x, W x ∂μ) + s^2/2 * ∫ x, W x^2 ∂μ) := by
  have hi : Integrable (fun x => 1 - s * W x + s^2/2 * W x^2) μ :=
    ((integrable_const 1).sub (hW.const_mul s)).add (hW2.const_mul _)
  have h := integral_mono (μ := μ) (f := fun x => exp (-(s * W x)))
    (Integrable.of_mem_Icc 0 1 (measurable_exp.comp_aemeasurable
      (hW.aemeasurable.const_mul s).neg) (ae_of_all _ fun x =>
        ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (h0 x)))⟩)) hi
    (fun x => by
      have := exp_neg_quad (mul_nonneg hs (h0 x))
      change exp (-(s * W x)) ≤ 1 - s * W x + s^2/2 * W x^2
      linarith [show (s * W x)^2/2 = s^2/2 * W x^2 by ring])
  refine h.trans ?_
  have hi1 : Integrable (fun x => 1 - s * W x) μ := (integrable_const 1).sub (hW.const_mul s)
  rw [integral_add hi1 (hW2.const_mul _), integral_sub (integrable_const 1) (hW.const_mul s), integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [add_one_le_exp (-(s * ∫ x, W x ∂μ) + s^2/2 * ∫ x, W x^2 ∂μ)]

theorem min_split {D W M : ℝ} (hW : 0 ≤ W) :
    min (D + W) M = min D M + min W (M - min D M) := by
  rcases le_total D M with h | h
  · rw [min_eq_left h, ← min_add_add_left]; congr 1; ring
  · rw [min_eq_right h, sub_self, min_eq_right hW, min_eq_right (h.trans (le_add_of_nonneg_right hW))]
    ring

theorem clip_sq (W : ℝ) {d : ℝ} (hd : 0 < d) : W - W^2/(4*d) ≤ min W d := by
  refine le_min (sub_le_self _ (by positivity)) ?_
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (W - 2*d)]

/-- The exponential moment of a cost D + W clipped at M, times the length a. The mean of a W
is at most F. Either W has bounded kurtosis, or its mean is so small that the cap suffices. -/
theorem laplace_clip {W : Ω → ℝ} {D M v F a h θ : ℝ} (hW : Integrable W μ)
    (hW2 : Integrable (fun x => W x^2) μ) (h0 : ∀ x, 0 ≤ W x) (hM : 0 < M)
    (hv : ∫ x, W x ∂μ = v) (ha : 0 < a) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hF : a*v ≤ F)
    (hk : (∫ x, W x^2 ∂μ) ≤ 5*v^2 ∨ a^2*√v ≤ h) (hD : 0 ≤ D) :
    ∫ x, exp (-(θ*a*min (D + W x) M)) ∂μ ≤
      exp (-(θ*a*(1 - 25/8*F*θ) * ∫ x, min (D + W x) M ∂μ) + θ^2/2*(M*√M*h)) := by
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg h0
  have hF0 : 0 ≤ F := le_trans (by positivity) hF
  let D' := min D M
  let d := M - D'
  have hD' : 0 ≤ D' := le_min hD hM.le
  have hd : 0 ≤ d := sub_nonneg.mpr (min_le_right _ _)
  have hdM : d ≤ M := sub_le_self _ hD'
  let U := fun x => min (W x) d
  have hU0 (x) : 0 ≤ U x := le_min (h0 x) hd
  have hUi : Integrable U μ := hW.inf (integrable_const d)
  have hU2 : Integrable (fun x => U x^2) μ := by
    refine Integrable.of_mem_Icc 0 (d^2) (hUi.aemeasurable.pow_const 2) (ae_of_all _ fun x => ?_)
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (hU0 x) (min_le_right _ _) 2⟩
  let u := ∫ x, U x ∂μ
  have hu0 : 0 ≤ u := integral_nonneg hU0
  have huv : u ≤ v := hv ▸ integral_mono hUi hW fun x => min_le_left _ _
  have hud : u ≤ d := by
    have := integral_mono hUi (integrable_const d) fun x => min_le_right (W x) d
    simpa using this
  have hsq : ∫ x, U x^2 ∂μ ≤ d*u := by
    rw [← integral_const_mul]
    refine integral_mono hU2 (hUi.const_mul d) fun x => ?_
    change U x^2 ≤ d * U x
    rw [sq]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hU0 x)
  have e (x) : min (D + W x) M = D' + U x := min_split (h0 x)
  have hZ : ∫ x, min (D + W x) M ∂μ = D' + u := by
    simp only [e]; rw [integral_add (integrable_const _) hUi]; simp [u]
  have hL := laplace_quad hUi hU2 hU0 (mul_nonneg hθ ha.le)
  have key : a^2 * ∫ x, U x^2 ∂μ ≤ 25/4*F*(a*u) + M*√M*h := by
    have hs : 0 ≤ ∫ x, U x^2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hMh : 0 ≤ M*√M*h := by positivity
    rcases hk with hk | hk
    · refine le_trans ?_ (le_add_of_nonneg_right hMh)
      by_cases hc : a*d ≤ 25/4*F
      · calc a^2 * ∫ x, U x^2 ∂μ ≤ a^2*(d*u) := by gcongr
          _ = a*d*(a*u) := by ring
          _ ≤ _ := by gcongr
      · push Not at hc
        have hd0 : 0 < d := by
          rcases hd.eq_or_lt with h | h
          · rw [← h] at hc; nlinarith
          · exact h
        have h1 := integral_mono (hW.sub (hW2.div_const (4*d))) hUi fun x => clip_sq (W x) hd0
        have h2 : v - (∫ x, W x^2 ∂μ)/(4*d) ≤ u := by
          refine le_trans (le_of_eq ?_) h1
          rw [← hv, ← integral_div, ← integral_sub hW (hW2.div_const _)]; rfl
        have h3 : 4/5*v ≤ u := by
          have h4 : (∫ x, W x^2 ∂μ)/(4*d) ≤ v/5 := by
            rw [div_le_iff₀ (by positivity)]
            have h5 : 25*v ≤ 4*d := by nlinarith
            nlinarith
          linarith
        have h6 : ∫ x, U x^2 ∂μ ≤ 5*v^2 := (integral_mono hU2 hW2 fun x =>
          pow_le_pow_left₀ (hU0 x) (min_le_left _ _) 2).trans hk
        calc a^2 * ∫ x, U x^2 ∂μ ≤ a^2*(5*v^2) := by gcongr
          _ = 5*(a*v)*(a*v) := by ring
          _ ≤ 5*F*(a*v) := by gcongr
          _ ≤ 5*F*(a*(5/4*u)) := by gcongr; linarith
          _ = _ := by ring
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have h1 : u ≤ √M*√v := by
        rw [← Real.sqrt_mul hM.le]
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]; exact mul_le_mul (hud.trans hdM) huv hu0 hM.le
      calc a^2 * ∫ x, U x^2 ∂μ ≤ a^2*(M*(√M*√v)) := by
            gcongr; exact hsq.trans (mul_le_mul hdM h1 hu0 hM.le)
        _ = M*√M*(a^2*√v) := by ring
        _ ≤ _ := by gcongr
  calc ∫ x, exp (-(θ*a*min (D + W x) M)) ∂μ
      = exp (-(θ*a*D')) * ∫ x, exp (-(θ*a*U x)) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [e, ← exp_add]; congr 1; ring
    _ ≤ exp (-(θ*a*D')) * exp (-(θ*a*u) + (θ*a)^2/2 * ∫ x, U x^2 ∂μ) := by gcongr
    _ ≤ _ := by
      rw [← exp_add, hZ]
      apply exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left key (show 0 ≤ θ^2/2 by positivity)
      have h2 : 0 ≤ θ*a*(25/8*F*θ)*D' := by positivity
      linarith [show θ^2/2*(25/4*F*(a*u)) = θ*a*(25/8*F*θ)*u by ring,
        show (θ*a)^2/2 * ∫ x, U x^2 ∂μ = θ^2/2*(a^2*∫ x, U x^2 ∂μ) by ring]

end OracleCount.Information
