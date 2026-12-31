module

public import BrownianRange.Cov
public import BrownianRange.Certificate
public import BrownianRange.Price
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # The mean of the lower bound

The smoothing part contributes exactly b/2 per unit time, for every length T. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {b t T : ℝ}

theorem bwd_cont {w : ℝ → ℝ} (hw : Continuous w) (hb : b ≠ 0) (T : ℝ) : Continuous (bwd b T w) := by
  have h : bwd b T w = fun t => 2/b * slope b T w t - fwd b w t := by
    funext t; unfold slope; field_simp; ring
  rw [h]
  exact ((slope_cont hw b T).const_mul _).sub (fwd_cont hw b)

theorem fwd_meas (b t : ℝ) : Measurable fun W : Path => fwd b W t :=
  (ContinuousMap.measurable_eval _).sub (weight_meas (f := fun r => b * exp (b*(r-t))) (by fun_prop))

theorem bwd_meas (b T t : ℝ) : Measurable fun W : Path => bwd b T W t :=
  (((ContinuousMap.measurable_eval _).const_mul _).sub (ContinuousMap.measurable_eval _)).add
    (weight_meas (f := fun r => b * exp (b*(t-r))) (by fun_prop))

/-- Time on [0,T] and an independent path. -/
abbrev strip (T : ℝ) : Measure (ℝ × Path) := (volume.restrict (Ioc 0 T)).prod wiener

theorem joint_meas {F : ℝ → Path → ℝ} (h1 : ∀ W, Continuous fun t => F t W)
    (h2 : ∀ t, Measurable (F t)) : Measurable (Function.uncurry F) := by
  have := measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) (W : Path) => F t W) h1 h2
  exact this

theorem strip_L2 {F : ℝ → Path → ℝ} (h1 : ∀ W, Continuous fun t => F t W)
    (h2 : ∀ t, Measurable (F t)) (h3 : ∀ t ∈ Ioc 0 T, MemLp (F t) 2 wiener) {g : ℝ → ℝ}
    (hg : Continuous g) (h4 : ∀ t ∈ Ioc 0 T, ∫ W, F t W * F t W ∂wiener = g t) :
    MemLp (Function.uncurry F) 2 (strip T) := by
  have hm := (joint_meas h1 h2).aestronglyMeasurable (μ := strip T)
  refine (memLp_two_iff_integrable_sq hm).2 ((integrable_prod_iff (hm.pow 2)).2 ⟨?_, ?_⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (h3 t ht).integrable_sq
  · refine ((hg.integrableOn_Icc (μ := volume) (a := 0) (b := T)).mono_set
      Ioc_subset_Icc_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← h4 t ht]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    change F t W * F t W = ‖(F t W)^2‖
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]

theorem strip_eval (T : ℝ) : MemLp (fun p : ℝ × Path => p.2 p.1) 2 (strip T) :=
  strip_L2 (F := fun t W => W t) (fun W => W.continuous) (fun t => ContinuousMap.measurable_eval t)
    (fun t ht => eval_L2 ht.1.le) (g := fun t => min t t) (by fun_prop)
    fun t ht => eval_cov ht.1.le ht.1.le

theorem strip_fwd (hb : b ≠ 0) (T : ℝ) : MemLp (fun p : ℝ × Path => fwd b p.2 p.1) 2 (strip T) :=
  strip_L2 (F := fun t W => fwd b W t) (fun W => fwd_cont W.continuous b) (fun t => fwd_meas b t)
    (fun t ht => fwd_L2 b ht.1.le)
    (g := fun t => exp (b*(t-t)) * (1 - exp (-(2*b*t)))/(2*b)) (by fun_prop)
    fun t ht => fwd_fwd hb ht.1.le le_rfl

theorem strip_bwd (hb : b ≠ 0) (T : ℝ) : MemLp (fun p : ℝ × Path => bwd b T p.2 p.1) 2 (strip T) :=
  strip_L2 (F := fun t W => bwd b T W t) (fun W => bwd_cont W.continuous hb T)
    (fun t => bwd_meas b T t) (fun t ht => bwd_L2 b ht.1.le ht.2)
    (g := fun t => exp (b*(t-t)) * (1 - exp (-(2*b*(T-t))))/(2*b)) (by fun_prop)
    fun t ht => bwd_bwd hb ht.1.le le_rfl ht.2

/-- The part of the dual bound that comes from smoothing. -/
def base (b T : ℝ) (t : ℝ) (W : Path) : ℝ :=
  2 * curv b T W t * W t + slope b T W t^2 + curv b T W t^2/b^2

theorem base_eq (hb : b ≠ 0) (T t : ℝ) (W : Path) : base b T t W =
    b^2 * (bwd b T W t * W t) - b^2 * (fwd b W t * W t) +
      b^2/2 * (fwd b W t * fwd b W t) + b^2/2 * (bwd b T W t * bwd b T W t) := by
  unfold base curv slope; field_simp; ring

theorem base_integrable (hb : b ≠ 0) (T : ℝ) :
    Integrable (fun p : ℝ × Path => base b T p.1 p.2) (strip T) := by
  simp only [base_eq hb]
  have h1 := strip_eval T
  have h2 := strip_fwd hb T
  have h3 := strip_bwd hb T
  exact ((((h3.integrable_mul h1).const_mul _).sub ((h2.integrable_mul h1).const_mul _)).add
    ((h2.integrable_mul h2).const_mul _)).add ((h3.integrable_mul h3).const_mul _)

theorem base_mean (hb : 0 < b) (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ W, base b T t W ∂wiener ≤ b * exp (b*(0-t)) - b/2 := by
  simp only [base_eq hb.ne']
  have h1 := eval_L2 ht
  have h2 := fwd_L2 b ht
  have h3 := bwd_L2 b ht htT
  have i1 : Integrable (fun W : Path => b^2 * (bwd b T W t * W t)) wiener :=
    (h3.integrable_mul h1).const_mul _
  have i2 : Integrable (fun W : Path => b^2 * (fwd b W t * W t)) wiener :=
    (h2.integrable_mul h1).const_mul _
  have i3 : Integrable (fun W : Path => b^2/2 * (fwd b W t * fwd b W t)) wiener :=
    (h2.integrable_mul h2).const_mul _
  have i4 : Integrable (fun W : Path => b^2/2 * (bwd b T W t * bwd b T W t)) wiener :=
    (h3.integrable_mul h3).const_mul _
  have i5 : Integrable (fun W : Path => b^2 * (bwd b T W t * W t) - b^2 * (fwd b W t * W t))
    wiener := i1.sub i2
  have i6 : Integrable (fun W : Path => b^2 * (bwd b T W t * W t) - b^2 * (fwd b W t * W t) +
    b^2/2 * (fwd b W t * fwd b W t)) wiener := i5.add i3
  rw [integral_add i6 i4, integral_add i5 i3, integral_sub i1 i2]
  simp only [integral_const_mul]
  rw [bwd_past b ht le_rfl htT, fwd_eval hb.ne' ht le_rfl, fwd_fwd hb.ne' ht le_rfl,
    bwd_bwd hb.ne' ht le_rfl htT]
  simp only [sub_self, mul_zero, exp_zero, one_mul]
  have e1 := (exp_pos (-(2*b*t))).le
  have e2 := (exp_pos (-(2*b*(T-t)))).le
  have : b^2*0 - b^2*((1-exp (b*(0-t)))/b) + b^2/2*((1-exp (-(2*b*t)))/(2*b)) +
      b^2/2*((1-exp (-(2*b*(T-t))))/(2*b)) =
      b*exp (b*(0-t)) - b/2 - b/4*(exp (-(2*b*t)) + exp (-(2*b*(T-t)))) := by
    field_simp; ring
  rw [mul_zero] at this
  rw [this]
  have := mul_nonneg hb.le (add_nonneg e1 e2)
  linarith

theorem end_mean (hb : 0 < b) (hT : 0 ≤ T) :
    ∫ W : Path, 2 * slope b T W T * W T ∂wiener = 1 - exp (b*(0-T)) := by
  have h (W : Path) : 2 * slope b T W T * W T = b * (fwd b W T * W T) := by
    simp only [slope, bwd, sub_self, mul_zero, exp_zero, intervalIntegral.integral_same]; ring
  simp only [h, integral_const_mul]
  rw [fwd_eval hb.ne' hT le_rfl]
  simp only [sub_self, mul_zero, exp_zero]
  field_simp

end OracleCount.BrownianRange
