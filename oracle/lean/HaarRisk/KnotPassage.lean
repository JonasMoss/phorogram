module

public import HaarRisk.KnotListSmall
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
import Mathlib.Tactic

/-! # A drifted Brownian maximum near zero

See oracle/notes/knot-stein.md, "Small probability of missing the improvement".
The Laplace transform at one of the first passage time of 2z suffices. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.ListGap
open MeasureTheory ProbabilityTheory Real Set Free TauCeti.Probability
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {δ a : ℝ}

theorem passage (hW : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T z : ℝ} (hT : 0 < T) (hz : 0 < z) (b : ℝ) :
    P.real {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ T → W t ω - b*t ≤ z} ≤
      2*(b + √(b^2+2))/(1-exp (-T))*z := by
  classical
  let X := driftedBrownian (-b) 1 W
  let τ := levelPassageTime X (2*z)
  let f := {ω | τ ω < ⊤}.indicator (fun ω => exp (-1 * ((τ ω).untopD 0 : ℝ≥0)))
  have hf : (∫ ω, f ω ∂P) = exp (2*z*(-b - √(b^2+2))) := by
    have hw := (hW.isFilteredPreBrownianReal_natural (fun t => (hm t).stronglyMeasurable))
    have h := hw.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian hc h0 (-b)
        (by positivity : 0 < 2*z) (by norm_num : (0:ℝ) ≤ 1)
    rw [neg_sq, mul_one] at h
    exact h
  have hi : Integrable f P := by
    by_contra h
    rw [integral_undef h] at hf
    exact (exp_pos _).ne hf
  have hle (ω) : f ω ≤ 1 := by
    simp only [f, indicator]
    split_ifs
    · exact exp_le_one_iff.mpr (by simp)
    exact zero_le_one
  have hsub : {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ T → W t ω - b*t ≤ z} ⊆
      {ω | 1-exp (-T) ≤ 1-f ω} := by
    intro ω hw
    apply sub_le_sub_left
    by_cases he : τ ω < ⊤
    · rw [show f ω = exp (-1 * ((τ ω).untopD 0 : ℝ≥0)) from indicator_of_mem he _]
      apply exp_le_exp.mpr
      let t := (τ ω).untopD 0
      have ht : T < (t : ℝ) := by
        by_contra! ht
        have hxt : X t ω = 2*z :=
          (levelPassageTime_spec_of_lt_top (continuous_driftedBrownian (-b) 1 (hc ω))
            (by simp [h0]; positivity) he).1
        simp only [X,driftedBrownian_apply,one_mul] at hxt
        linarith [hw t ht]
      change -1*(t:ℝ) ≤ -T
      linarith
    rw [show f ω = 0 from indicator_of_notMem he _]
    exact (exp_pos _).le
  have hfg : Integrable (fun ω => 1-f ω) P := (integrable_const _).sub hi
  have he := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => sub_nonneg.mpr (hle ω)) hfg (1-exp (-T))
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul, hf] at he
  have hp : 0 < 1-exp (-T) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ (1-exp (-T))]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hp.le).trans (he.trans ?_)
  linarith only [add_one_le_exp (2*z*(-b - √(b^2+2)))]

theorem low_bound (hW : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (W · ω)) (hd : 0 < δ) (ha : 0 ≤ a) (s : Site a δ)
    (A σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (z : ℝ) (hz : 0 < z) :
    P.real (low (path W) s A σ z) ≤ 2*(speed δ A + √((speed δ A)^2+2))/(1-exp (-(δ/20))) * z := by
  let Y (t : ℝ≥0) (ω : Ω) := σ * (W (s.x.toNNReal+t) ω - W s.x.toNNReal ω)
  have hY : IsPreBrownianReal Y P := by
    rcases hσ with rfl|rfl
    · simpa [Y] using hW.shift s.x.toNNReal
    · simpa [Y, Pi.neg_def] using (hW.shift s.x.toNNReal).neg
  have hYm (t) : Measurable (Y t) := measurable_const.mul ((hm _).sub (hm _))
  have hYc (ω) : Continuous (Y · ω) :=
    continuous_const.mul (((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const)
  have hY0 (ω) : Y 0 ω = 0 := by simp [Y]
  apply le_trans _ (passage hY hYm hYc hY0 (by positivity : 0 < δ/20) hz (speed δ A))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω t ht
  have h := hω (t : ℝ) t.coe_nonneg ht
  have hx : 0 ≤ s.x := by linarith [s.ha,s.hl]
  simp only [path, Real.toNNReal_add hx t.coe_nonneg, Real.toNNReal_coe] at h
  unfold Y
  linarith only [h]

end OracleCount.Knot.ListGap
