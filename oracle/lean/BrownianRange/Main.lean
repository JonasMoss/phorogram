module

public import BrownianRange.LowerNumber
public import BrownianRange.UpperNumber
public import Information.SampleFactor
import Mathlib.Tactic

/-! # Numerical bounds for the constant C

`sharpC_between`: 0.11826 < C < 0.32509. `factor_between` and `hindsight_between` turn this into
bounds for the value of hindsight in observations. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open SharpRisk Information GeneralPilot

/-- **The constant C lies between 0.11826 and 0.32509.** -/
theorem sharpC_between : (0.11826:ℝ) < sharpC ∧ sharpC < (0.32509:ℝ) := ⟨sharpC_gt, sharpC_lt⟩

/-- The factor 3/(4C^{3/2}) lies between 4.046 and 18.45. -/
theorem factor_between :
    (4.046:ℝ) < 3/(4*sharpC^(3/2:ℝ)) ∧ 3/(4*sharpC^(3/2:ℝ)) < (18.45:ℝ) := by
  obtain ⟨h1, h2⟩ := sharpC_between
  have h0 : 0 < sharpC := lt_trans (by norm_num) h1
  have hp : 0 < sharpC^(3/2:ℝ) := Real.rpow_pos_of_pos h0 _
  have hs : (sharpC^(3/2:ℝ))^2 = sharpC^3 := by
    rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_natCast]; norm_num
  have l3 : (0.11826:ℝ)^3 < sharpC^3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have u3 : sharpC^3 < (0.32509:ℝ)^3 := pow_lt_pow_left₀ h2 h0.le (by norm_num)
  rw [← hs] at l3 u3
  generalize sharpC^(3/2:ℝ) = x at *
  have a1 : x < 0.18536 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (u3.trans (by norm_num))
  have a2 : 0.040668 < x := lt_of_pow_lt_pow_left₀ 2 hp.le (lt_trans (by norm_num) l3)
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num at *; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num at *; linarith

/-- **Hindsight is worth more than 4.046 and less than 18.45 times the sample size**, for every
density in H¹[0,1] that is not uniform and every large n. -/
theorem hindsight_between {f : ℝ → ℝ} (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∀ᶠ n : ℕ in atTop, (4.046:ℝ) < (sampleNeeded f n : ℝ)/n ∧ (sampleNeeded f n : ℝ)/n < 18.45 := by
  have h := (sample_factor hf hne).2.1
  exact (h.eventually_const_lt factor_between.1).and (h.eventually_lt_const factor_between.2)

/-- The hypotheses hold for f(x) = 1/2 + x. -/
example : ∀ᶠ n : ℕ in atTop,
    (4.046:ℝ) < (sampleNeeded density n : ℝ)/n ∧ (sampleNeeded density n : ℝ)/n < 18.45 :=
  hindsight_between density_h1 ⟨0, by simp, by norm_num [density]⟩

/-- The bounds in terms of Brownian motion on a finite interval. -/
example {T : ℝ} (hT : 0 < T) : (0.11826:ℝ) < (∫ w, BrownianC.pinOpt T
    (BrownianC.path (fun (t : NNReal) (w : Penalised.Local.Path) => w t) w)
      ∂Penalised.Local.wiener) / T :=
  sharpC_gt.trans_le (BrownianC.sharpC_bracket Penalised.Local.wiener_brownian hT).2

end OracleCount.BrownianRange
