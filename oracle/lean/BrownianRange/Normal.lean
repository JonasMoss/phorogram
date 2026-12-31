module

public import BrownianRange.Cov
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic

/-! # Linear functionals of the Brownian path are normal

`Lin` is the class of pointwise limits of finite combinations of values of the path. It is a linear
space, it contains the integrals against a continuous weight, and its members are centred normal. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

/-- A finite combination of values of the path. -/
def combo (c : ℝ≥0 →₀ ℝ) (W : Path) : ℝ := c.sum fun u a => a * W u

/-- Pointwise limits of finite combinations. -/
def Lin (Y : Path → ℝ) : Prop :=
  ∃ c : ℕ → ℝ≥0 →₀ ℝ, ∀ W, Tendsto (fun n => combo (c n) W) atTop (𝓝 (Y W))

variable {Y Z : Path → ℝ} {a c t : ℝ}

theorem Lin.add (hY : Lin Y) (hZ : Lin Z) : Lin fun W => Y W + Z W := by
  obtain ⟨c, hc⟩ := hY
  obtain ⟨d, hd⟩ := hZ
  refine ⟨fun n => c n + d n, fun W => ((hc W).add (hd W)).congr fun n => ?_⟩
  exact (Finsupp.sum_add_index' (by simp) (by intros; ring)).symm

theorem Lin.mul (a : ℝ) (hY : Lin Y) : Lin fun W => a * Y W := by
  obtain ⟨c, hc⟩ := hY
  refine ⟨fun n => a • c n, fun W => ((hc W).const_mul a).congr fun n => ?_⟩
  unfold combo
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
  simp [mul_assoc]

theorem Lin.zero : Lin fun _ => 0 := ⟨fun _ => 0, fun W => by simp [combo]⟩

theorem Lin.sum {ι : Type*} (s : Finset ι) {Y : ι → Path → ℝ} (h : ∀ i, Lin (Y i)) :
    Lin fun W => ∑ i ∈ s, Y i W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lin.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Lin.eval (ht : 0 ≤ t) : Lin fun W => W t :=
  ⟨fun _ => Finsupp.single t.toNNReal 1, fun W => by
    have e : combo (Finsupp.single t.toNNReal 1) W = W t := by
      unfold combo
      rw [Finsupp.sum_single_index (zero_mul _), one_mul, Real.coe_toNNReal _ ht]
    simp only [e]
    exact tendsto_const_nhds⟩

/-- Riemann sums. -/
theorem riemann {g : ℝ → ℝ} (hg : Continuous g) (hac : a ≤ c) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1), (c-a)/((n:ℝ)+1) * g (a + k*((c-a)/((n:ℝ)+1))))
      atTop (𝓝 (∫ r in a..c, g r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Icc a c))
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hu⟩ := hu (ε/(c-a+1)) (by have := sub_nonneg.2 hac; positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((c-a)/δ)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := sub_nonneg.2 hac
  set h := (c-a)/((n:ℝ)+1) with hh
  have hh0 : 0 ≤ h := by positivity
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hnh : ((n:ℝ)+1)*h = c-a := by rw [hh]; field_simp
  have e : ∫ r in a..c, g r = ∑ k ∈ Finset.range (n+1), ∫ r in (a+(k:ℕ)*h)..(a+(k+1:ℕ)*h), g r := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => a+k*h)
      fun k _ => hg.intervalIntegrable _ _]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    congr 1; push_cast; linarith
  rw [e, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hb : ∀ k ∈ Finset.range (n+1), |h * g (a+k*h) - ∫ r in (a+(k:ℕ)*h)..(a+(k+1:ℕ)*h), g r| ≤
      ε/(c-a+1) * h := by
    intro k hk
    have hk' : (k:ℝ)+1 ≤ n+1 := by exact_mod_cast Finset.mem_range.1 hk
    have e1 : h * g (a+k*h) = ∫ _ in (a+(k:ℕ)*h)..(a+(k+1:ℕ)*h), g (a+k*h) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [e1, ← intervalIntegral.integral_sub (by simp) (hg.intervalIntegrable _ _)]
    have hle : a+(k:ℕ)*h ≤ a+(k+1:ℕ)*h := by push_cast; nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a+(k:ℕ)*h) (b := a+(k+1:ℕ)*h)
      (C := ε/(c-a+1)) (f := fun r => g (a+k*h) - g r) fun r hr => by
        rw [uIoc_of_le hle] at hr
        push_cast at hr
        have hkh : 0 ≤ (k:ℝ)*h := by positivity
        have h3 : ((k:ℝ)+1)*h ≤ c-a := by rw [← hnh]; gcongr
        refine (hu _ ⟨by linarith, by nlinarith⟩ r ⟨by linarith [hr.1], by linarith [hr.2]⟩ ?_).le
        rw [Real.dist_eq, abs_lt]
        constructor <;> nlinarith [hr.1, hr.2]
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [show a+(k+1:ℕ)*h - (a+(k:ℕ)*h) = h by push_cast; ring, abs_of_nonneg hh0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hb).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have : ((n:ℝ)+1)*(ε/(c-a+1)*h) = ε*((c-a)/(c-a+1)) := by rw [← hnh]; ring
  rw [this]
  exact mul_lt_of_lt_one_right hε ((div_lt_one (by linarith)).2 (by linarith))

theorem Lin.weight {f : ℝ → ℝ} (hf : Continuous f) (ha : 0 ≤ a) (hac : a ≤ c) :
    Lin fun W => ∫ r in a..c, f r * W r := by
  have h0 := sub_nonneg.2 hac
  refine ⟨fun n => ∑ k ∈ Finset.range (n+1), Finsupp.single
    (a + k*((c-a)/((n:ℝ)+1))).toNNReal ((c-a)/((n:ℝ)+1) * f (a + k*((c-a)/((n:ℝ)+1)))), fun W => ?_⟩
  refine (riemann (hf.mul W.continuous) hac).congr fun n => ?_
  unfold combo
  rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.sum_single_index (by simp), Real.coe_toNNReal _ (by positivity), Pi.mul_apply]
  ring

/-! ### The law -/

theorem combo_meas (c : ℝ≥0 →₀ ℝ) : Measurable (combo c) := by
  unfold combo Finsupp.sum
  exact Finset.measurable_sum _ fun u _ => (ContinuousMap.measurable_eval _).const_mul _

theorem Lin.meas (hY : Lin Y) : Measurable Y := by
  obtain ⟨c, hc⟩ := hY
  exact measurable_of_tendsto_metrizable (fun n => combo_meas (c n)) (tendsto_pi_nhds.2 hc)

theorem combo_law (c : ℝ≥0 →₀ ℝ) : ∃ v : ℝ≥0, wiener.map (combo c) = gaussianReal 0 v := by
  have h := wiener_brownian.toIsPreBrownianReal
  have h1 := (h.isGaussianProcess.hasGaussianLaw c.support).map_fun
    (∑ i : c.support, c i • ContinuousLinearMap.proj (R := ℝ) i)
  have e : (fun W : Path => (∑ i : c.support, c i • ContinuousLinearMap.proj (R := ℝ) i)
      (c.support.restrict fun t : ℝ≥0 => W t)) = combo c := by
    funext W
    simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Finset.restrict, smul_eq_mul, combo, Finsupp.sum]
    exact Finset.sum_coe_sort c.support fun u => c u * W u
  rw [e] at h1
  refine ⟨Var[combo c; wiener].toNNReal, h1.map_eq_gaussianReal.trans ?_⟩
  congr 1
  unfold combo Finsupp.sum
  rw [integral_finsetSum _ fun u _ => (h.integrable_eval u).const_mul _]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [integral_const_mul, h.integral_eval, mul_zero]

/-- Every member is centred normal. -/
theorem Lin.law (hY : Lin Y) :
    wiener.map Y = gaussianReal 0 (∫ W, Y W * Y W ∂wiener).toNNReal := by
  have hm := hY.meas
  obtain ⟨c, hc⟩ := hY
  choose v hv using fun n => combo_law (c n)
  have hp : IsProbabilityMeasure (wiener.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h1 (ξ : ℝ) : Tendsto (fun n => Complex.exp (-(v n * ξ^2/2 : ℝ))) atTop
      (𝓝 (charFun (wiener.map Y) ξ)) := by
    have e (n) : Complex.exp (-(v n * ξ^2/2 : ℝ)) =
        ∫ W, Complex.exp (ξ * combo (c n) W * Complex.I) ∂wiener := by
      rw [← integral_map (φ := combo (c n)) (f := fun x : ℝ => Complex.exp (ξ * x * Complex.I))
        (combo_meas _).aemeasurable (by fun_prop), hv n, ← charFun_apply_real, charFun_gaussianReal]
      congr 1; push_cast; ring
    simp_rw [e]
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun W => ?_)
      (Eventually.of_forall fun W => ?_)
    · exact (show Measurable fun W => Complex.exp (ξ * combo (c n) W * Complex.I) by
        have := combo_meas (c n); fun_prop).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · exact ((show Continuous fun x : ℝ => Complex.exp (ξ * x * Complex.I) by fun_prop).tendsto _).comp
        (hc W)
  obtain ⟨ξ, hξ, hne⟩ : ∃ ξ : ℝ, ξ ≠ 0 ∧ charFun (wiener.map Y) ξ ≠ 0 := by
    have hcont : Continuous (charFun (wiener.map Y)) := continuous_charFun
    have h2 : ∀ᶠ ξ in 𝓝 (0:ℝ), charFun (wiener.map Y) ξ ≠ 0 :=
      hcont.continuousAt.eventually_ne (by simp)
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨δ/2, by positivity, h3 (by rw [dist_zero_right, Real.norm_of_nonneg] <;> linarith)⟩
  have h2 := (h1 ξ).norm.log (norm_ne_zero_iff.2 hne)
  have h3 : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 (Real.log ‖charFun (wiener.map Y) ξ‖ * (-2/ξ^2))) := by
    refine (h2.mul_const (-2/ξ^2)).congr fun n => ?_
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, Real.log_exp]
    field_simp
  set w := Real.log ‖charFun (wiener.map Y) ξ‖ * (-2/ξ^2)
  have hw : 0 ≤ w := ge_of_tendsto' h3 fun n => (v n).2
  have h4 : wiener.map Y = gaussianReal 0 w.toNNReal := by
    refine Measure.ext_of_charFun ?_
    ext η
    refine tendsto_nhds_unique (h1 η) ?_
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hw]
    have : Continuous fun x : ℝ => Complex.exp (-(x * η^2/2 : ℝ)) := by fun_prop
    have h8 := (this.tendsto w).comp h3
    convert h8 using 2
    congr 1
    push_cast; ring_nf
  have h5 : ∫ W, Y W * Y W ∂wiener = w := by
    have h6 := integral_map (μ := wiener) (φ := Y) (f := fun x : ℝ => x*x) hm.aemeasurable
      (by fun_prop)
    rw [← h6, h4]
    have h7 := variance_id_gaussianReal (μ := 0) (v := w.toNNReal)
    rw [variance_eq_integral (by fun_prop)] at h7
    simpa [sq, hw] using h7
  rw [h5, h4]

end OracleCount.BrownianRange
