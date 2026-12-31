module

public import BrownianRange.Mean
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # Lower bounds for the constant C

`lower_bound`: every choice of a scale b, a slope H and a finite set of splits gives a lower bound. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)
open BrownianC SharpRisk

variable {b t T H K L : ℝ} {D : Finset ℝ}

theorem price_integrable (hD : D.Nonempty) (hD1 : ∀ d ∈ D, 0 < d ∧ d < 1) (hH : 0 < H) (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hw : worst D hD H ≤ ENNReal.ofReal K) :
    Integrable (fun p : ℝ × Path => price D hD H T p.1 p.2) (strip T) ∧
      ∫ p, price D hD H T p.1 p.2 ∂strip T ≤ T*K := by
  have hm := (price_continuous hD H T).measurable
  have h0 : 0 ≤ᵐ[strip T] fun p : ℝ × Path => price D hD H T p.1 p.2 :=
    Eventually.of_forall fun p => price_nonneg hD H T p.1 p.2
  have h1 : ∫⁻ p, ENNReal.ofReal (price D hD H T p.1 p.2) ∂strip T ≤ ENNReal.ofReal (T*K) := by
    have hm' : Measurable fun p : ℝ × Path => ENNReal.ofReal (price D hD H T p.1 p.2) :=
      ENNReal.measurable_ofReal.comp hm
    rw [strip, lintegral_prod _ hm'.aemeasurable]
    calc _ ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal K := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          exact (price_mean hD hD1 hH ht.1.le ht.2).trans hw
      _ = ENNReal.ofReal (T*K) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hT, mul_comm]
  have h2 : Integrable (fun p : ℝ × Path => price D hD H T p.1 p.2) (strip T) :=
    ⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal h0]
      exact h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h2, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hT hK) h1

private theorem moment (u v : ℝ) (α β γ : ℝ) (huv : u < v) :
    ∫ t in u..v, (α * ((v-t)*(t-u)) + β * ((v-t)*(t-u))^2/(v-u)^2 + γ * ((v-t)*(t-u))^3/(v-u)^4) =
      (α/6 + β/30 + γ/140) * (v-u)^3 := by
  have hd := (sub_pos.2 huv).ne'
  let l := v-u
  let F : ℝ → ℝ := fun t => let x := t-u
    α*(l*x^2/2 - x^3/3) + β*(l^2*x^3/3 - 2*l*x^4/4 + x^5/5)/(v-u)^2 +
      γ*(l^3*x^4/4 - 3*l^2*x^5/5 + 3*l*x^6/6 - x^7/7)/(v-u)^4
  have hF (t : ℝ) : HasDerivAt F
      (α * ((v-t)*(t-u)) + β * ((v-t)*(t-u))^2/(v-u)^2 + γ * ((v-t)*(t-u))^3/(v-u)^4) t := by
    have hx : HasDerivAt (fun t => t-u) 1 t := (hasDerivAt_id t).sub_const u
    have p (n : ℕ) := hx.pow n
    refine ((((((p 2).const_mul l).div_const 2).sub ((p 3).div_const 3)).const_mul α).add
      (((((((p 3).const_mul (l^2)).div_const 3).sub (((p 4).const_mul (2*l)).div_const 4)).add
        ((p 5).div_const 5)).const_mul β).div_const ((v-u)^2)) |>.add
      (((((((p 4).const_mul (l^3)).div_const 4).sub (((p 5).const_mul (3*l^2)).div_const 5)).add
        (((p 6).const_mul (3*l)).div_const 6)).sub ((p 7).div_const 7)).const_mul γ |>.div_const
          ((v-u)^4))).congr_deriv ?_
    simp only [l]
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F, l]
  field_simp
  ring

theorem price_time (hD : D.Nonempty) (H T c : ℝ) (W : Path) :
    Continuous fun t => c * price D hD H T t W := by
  have h : Continuous fun t : ℝ => ((t, W) : ℝ × Path) := by fun_prop
  have h2 := (price_continuous hD H T).comp h
  simp only [Function.comp_def] at h2
  exact h2.const_mul c

/-- The bound on one path. -/
theorem path_lower (hb : 0 < b) (hL : 0 < L) (hL1 : L < 1) (hD : D.Nonempty) {α β γ : ℝ}
    (hθ : ∀ k ∈ Icc (0:ℝ) (1/4), k^2 ≤ (α*k + β*k^2 + γ*k^3) * (1 - L*(1-2*k)))
    (hq : b^2*H^2*(2*α + 2*β/5 + 3*γ/35) ≤ 1) (hT : 0 < T) {W : Path} (hW : W 0 = 0) :
    2 * slope b T W T * W T -
      ∫ t in (0:ℝ)..T, dual b T W (fun t => b^2/L * price D hD H T t W) t ≤ pinOpt T W := by
  refine pin_lower W.continuous hW (price_time hD H T _ W) hb.ne' hT.le fun u v hu huv hv =>
    ⟨fun t => b^2*H^2*(α * ((v-t)*(t-u)) + β * ((v-t)*(t-u))^2/(v-u)^2 +
      γ * ((v-t)*(t-u))^3/(v-u)^4), by fun_prop, fun t ht => ?_, ?_⟩
  · have hd := sub_pos.2 huv
    set k := (v-t)*(t-u)/(v-u)^2 with hk
    have hz : 0 ≤ (v-t)*(t-u) := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ht.1)
    have hk0 : 0 ≤ k := by positivity
    have hk1 : k ≤ 1/4 := by
      rw [hk, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((v-t)-(t-u))]
    have h2 := chord_le hD hL (W := W) H hu huv hv ht (hθ k ⟨hk0, hk1⟩)
      (by nlinarith [mul_nonneg hL.le hk0])
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg b)).trans (le_of_eq ?_)
    rw [hk]; field_simp
  · rw [intervalIntegral.integral_const_mul, moment u v α β γ huv]
    have : 0 < (v-u)^3 := pow_pos (sub_pos.2 huv) 3
    nlinarith

theorem pin_path (T : ℝ) (W : Path) :
    pinOpt T (path (fun (t : ℝ≥0) (W : Path) => W t) W) = pinOpt T W := by
  refine iInf_congr fun B => Finset.sum_congr rfl fun e he => ?_
  have hp := B.2.proper e he
  simp only [pinCost, path, Real.coe_toNNReal _ hp.1, Real.coe_toNNReal _ (hp.1.trans hp.2.1.le)]

/-- **A lower bound for C from any scale b, slope H and splits D.** The three numbers α, β, γ make a
cubic that dominates k²/(1-L(1-2k)) on [0,1/4]. -/
theorem lower_bound (hb : 0 < b) (hH : 0 < H) (hL : 0 < L) (hL1 : L < 1) (hD : D.Nonempty)
    (hD1 : ∀ d ∈ D, 0 < d ∧ d < 1) (hK : 0 ≤ K) (hw : worst D hD H ≤ ENNReal.ofReal K) {α β γ : ℝ}
    (hθ : ∀ k ∈ Icc (0:ℝ) (1/4), k^2 ≤ (α*k + β*k^2 + γ*k^3) * (1 - L*(1-2*k)))
    (hq : b^2*H^2*(2*α + 2*β/5 + 3*γ/35) ≤ 1) :
    b/2 - b^2/L*K ≤ sharpC := by
  have main (T : ℝ) (hT : 0 < T) : (b/2 - b^2/L*K) * T ≤ ∫ W : Path,
      pinOpt T (path (fun (t : ℝ≥0) (W : Path) => W t) W) ∂wiener := by
    have hbi := base_integrable hb.ne' T
    obtain ⟨hpi, hpm⟩ := price_integrable hD hD1 hH hT.le hK hw
    have hpi' : Integrable (fun p : ℝ × Path => b^2/L * price D hD H T p.1 p.2) (strip T) :=
      hpi.const_mul _
    have hdi : Integrable (fun p : ℝ × Path => base b T p.1 p.2 + b^2/L * price D hD H T p.1 p.2)
        (strip T) := hbi.add hpi'
    have hdi' : Integrable (fun W : Path => ∫ t in Ioc 0 T,
        (base b T t W + b^2/L * price D hD H T t W)) wiener := hdi.integral_prod_right
    have hei : Integrable (fun W : Path => 2 * slope b T W T * W T) wiener := by
      have h (W : Path) : 2 * slope b T W T * W T = b * (fwd b W T * W T) := by
        simp only [slope, bwd, sub_self, mul_zero, exp_zero, intervalIntegral.integral_same]; ring
      simp only [h]
      exact ((fwd_L2 b hT.le).integrable_mul (eval_L2 hT.le)).const_mul _
    have hle : (∫ W : Path, (2 * slope b T W T * W T -
        ∫ t in Ioc 0 T, (base b T t W + b^2/L * price D hD H T t W)) ∂wiener) ≤
        ∫ W : Path, pinOpt T (path (fun (t : ℝ≥0) (W : Path) => W t) W) ∂wiener := by
      refine integral_mono_ae (hei.sub hdi') (pinOpt_integrable wiener_brownian T) ?_
      filter_upwards [start_zero] with W hW
      have := path_lower (T := T) hb hL hL1 hD hθ hq hT hW
      rw [intervalIntegral.integral_of_le hT.le] at this
      rw [pin_path]
      exact this
    refine le_trans ?_ hle
    have hsw : ∫ W : Path, (∫ t in Ioc 0 T, (base b T t W + b^2/L * price D hD H T t W)) ∂wiener =
        ∫ p, (base b T p.1 p.2 + b^2/L * price D hD H T p.1 p.2) ∂strip T :=
      (integral_prod_symm _ hdi).symm
    have hb1 : ∫ p, base b T p.1 p.2 ∂strip T ≤ (1 - exp (b*(0-T))) - b/2*T := by
      rw [strip, integral_prod _ hbi]
      have h3 : ∫ t in (0:ℝ)..T, (b * exp (b*(0-t)) - b/2) = (1 - exp (b*(0-T))) - b/2*T := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => -exp (b*(0-t)) - b/2*t) (fun t _ => ?_)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        · simp; ring
        · have := (((((hasDerivAt_id t).const_sub 0).const_mul b).exp).neg).sub
            ((hasDerivAt_id t).const_mul (b/2))
          refine this.congr_deriv ?_
          simp only [id]; ring
      rw [← h3, intervalIntegral.integral_of_le hT.le]
      refine setIntegral_mono_on hbi.integral_prod_left ?_ measurableSet_Ioc
        fun t ht => base_mean hb ht.1.le ht.2
      exact ((show Continuous fun t => b * exp (b*(0-t)) - b/2 by fun_prop).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    rw [integral_sub hei hdi', hsw, integral_add hbi hpi', integral_const_mul, end_mean hb hT.le]
    have := mul_le_mul_of_nonneg_left hpm (show 0 ≤ b^2/L by positivity)
    nlinarith
  refine ge_of_tendsto (pin_tendsto wiener_brownian) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (le_div_iff₀ hT).2 (main T hT)

end OracleCount.BrownianRange
