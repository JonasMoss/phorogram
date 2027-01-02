import PricedTree.Field
import OneCut.Chi
import Mathlib.Tactic

/-! The expected gain is bounded once t - 1 - log t ≥ 2 log 4. The exponential moment x of the
gain obeys x ↦ 1 + a x² with a ≤ 1/4, and this map keeps [0,2]. No count of trees is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace OracleCount.PricedTree

/-- The moment generating function of Z², as a lower integral, at (1 - 1/v)/2. -/
theorem sq_moment {v : ℝ} (hv : 0 < v) :
    ∫⁻ x, ENNReal.ofReal (exp ((1-1/v)/2*x^2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (exp (log v/2)) := by
  have h : (1-1/v)/2 < 1/2 := by have := one_div_pos.mpr hv; linarith
  obtain ⟨h1, h2⟩ := OneCut.sq_mgf h
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => (exp_pos _).le), h2]
  congr 2
  rw [show 1-2*((1-1/v)/2) = v⁻¹ by ring, log_inv]
  ring

theorem lintegral_split {F : Field → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Z, F Z ∂noise = ∫⁻ p, F (join p) ∂(gaussianReal 0 1).prod (noise.prod noise) :=
  (split.lintegral_comp hF).symm

theorem moment_le {t : ℝ} (ht : 1 < t) (h : 2*log 4 ≤ t - 1 - log t) (j : ℕ) :
    ∫⁻ Z, ENNReal.ofReal (exp ((1-1/t)/2*gain t j Z)) ∂noise ≤ 2 := by
  set θ := (1-1/t)/2 with hθ
  have hθ0 : 0 ≤ θ := by
    have := (div_le_one (by linarith)).mpr ht.le
    rw [hθ]; linarith
  induction j with
  | zero => simp [gain]
  | succ j ih =>
    have hm : Measurable fun Z => ENNReal.ofReal (exp (θ*gain t j Z)) := by fun_prop
    have hq : Measurable fun x : ℝ => ENNReal.ofReal (exp (θ*x^2)) := by fun_prop
    rw [lintegral_split (by fun_prop)]
    have h1 (p : ℝ × Field × Field) : ENNReal.ofReal (exp (θ*gain t (j+1) (join p))) ≤
        1 + ENNReal.ofReal (exp (-(θ*t))) * (ENNReal.ofReal (exp (θ*p.1^2)) *
          (ENNReal.ofReal (exp (θ*gain t j p.2.1)) * ENNReal.ofReal (exp (θ*gain t j p.2.2)))) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
        ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity), ← exp_add, ← exp_add, ← exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      change exp (θ * max 0 (p.1^2 - t + gain t j p.2.1 + gain t j p.2.2)) ≤ _
      rcases max_choice 0 (p.1^2 - t + gain t j p.2.1 + gain t j p.2.2) with e | e <;> rw [e]
      · rw [mul_zero, exp_zero]; linarith [exp_pos (-(θ*t) + (θ*p.1^2 +
          (θ*gain t j p.2.1 + θ*gain t j p.2.2)))]
      · rw [show θ*(p.1^2 - t + gain t j p.2.1 + gain t j p.2.2) = -(θ*t) + (θ*p.1^2 +
          (θ*gain t j p.2.1 + θ*gain t j p.2.2)) by ring]
        linarith
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (by fun_prop),
      lintegral_prod_mul (g := fun p : Field × Field => ENNReal.ofReal (exp (θ*gain t j p.1)) *
        ENNReal.ofReal (exp (θ*gain t j p.2))) hq.aemeasurable (by fun_prop),
      lintegral_prod_mul hm.aemeasurable hm.aemeasurable, sq_moment (by linarith), ← mul_assoc,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    have h2 : exp (-(θ*t) + log t/2) ≤ 1/4 := by
      have e : θ*t = (t-1)/2 := by rw [hθ]; field_simp
      rw [e, show (1/4:ℝ) = exp (-log 4) by rw [exp_neg, exp_log (by norm_num)]; norm_num]
      exact exp_le_exp.mpr (by linarith)
    calc _ ≤ 1 + ENNReal.ofReal (1/4) * (2*2) := by gcongr
      _ = 2 := by
        rw [show (2:ℝ≥0∞)*2 = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

theorem bounded_above {t : ℝ} (ht : 1 < t) (h : 2*log 4 ≤ t - 1 - log t) : Bounded t := by
  have hθ : 0 < (1-1/t)/2 := by
    have := (div_lt_one (by linarith)).mpr ht
    linarith
  refine ⟨2/((1-1/t)/2), ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [le_div_iff₀ hθ, mul_comm, meanGain, ← integral_const_mul]
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := noise)
    (f := fun Z => exp ((1-1/t)/2*gain t j Z)) (ae_of_all _ fun Z => (exp_pos _).le)
    (by fun_prop)
  have h2 := moment_le ht h j
  have hi : Integrable (fun Z => exp ((1-1/t)/2*gain t j Z)) noise := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z => (exp_pos _).le)]
    exact h2.trans_lt (by norm_num)
  refine (integral_mono ((gain_int t j).const_mul _) hi fun Z => ?_).trans ?_
  · change (1-1/t)/2*gain t j Z ≤ exp _
    linarith [add_one_le_exp ((1-1/t)/2*gain t j Z)]
  · rw [h1]
    exact ENNReal.toReal_mono (by norm_num) h2

end OracleCount.PricedTree
