import TautRange.Lower
import BrownianRange.Main
import Information.BestFixed
import Information.Positive
import TautString.Risk

/-! # Bounds for the constant of the taut string

* `tautG_eq`: G = 4^(2/3)/3 · E max(W(t) - t²).
* `tautG_between`: π^(-2/3) ≤ G < (3/4)^(2/3).
* `classicalK_eq`: the upper bound is the constant of the best partition fixed before the data.
* `string_between`: for large n the taut string has more than 1.43 times the risk of the oracle and
  a smaller risk than every partition fixed before the data, also one chosen with f known. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TautRange
open OracleCount.TautString SharpRisk Information GeneralPilot Real

/-- **G is 4^{2/3}/3 times the mean of the maximum of W(t) - t².** -/
theorem tautG_eq : tautG = 4^(2/3:ℝ)/3 * ∫ p, M p ∂two := by
  rw [Z_spec.2, mean_max M_int]; ring

private theorem cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

private theorem two_thirds {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^2 = x^(2/3:ℝ) := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

/-- **The constant of the taut string lies between π^(-2/3) and (3/4)^(2/3).** -/
theorem tautG_between : π^(-(2/3):ℝ) ≤ tautG ∧ tautG < (3/4:ℝ)^(2/3:ℝ) := by
  have h4 : (0:ℝ) < 4^(2/3:ℝ) := by positivity
  have hp := Real.pi_pos
  rw [Z_spec.2]
  constructor
  · have h := var_ge (a := (1/(4*π))^(1/3:ℝ)) (by positivity) (by
      rw [cube (by positivity)]; field_simp)
    rw [two_thirds (by positivity)] at h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h h4.le)
    rw [← Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg hp.le,
      ← Real.inv_rpow hp.le]
    congr 1; field_simp
  · have h := var_lt (b := (3/16)^(1/3:ℝ)) (by positivity) (by
      rw [cube (by norm_num)]; norm_num)
    rw [two_thirds (by norm_num)] at h
    refine (mul_lt_mul_of_pos_left h h4).trans_eq ?_
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num

/-- The constant of the best partition fixed before the data is (3/4)^(2/3). -/
theorem classicalK_eq : classicalK = (3/4:ℝ)^(2/3:ℝ) := by
  have h1 : 0 ≤ classicalK := by unfold classicalK; positivity
  have h6 := cube (show (0:ℝ) ≤ 6 by norm_num)
  have h7 : (0:ℝ) < 6^(1/3:ℝ) := by positivity
  refine (pow_left_inj₀ h1 (by positivity) (three_ne_zero)).1 ?_
  rw [← Real.rpow_mul_natCast (by norm_num)]
  have : classicalK^3 = 27/(8*(6^(1/3:ℝ))^3) := by unfold classicalK; field_simp; norm_num
  rw [this, h6]; norm_num

theorem tautG_gt : (0.4649:ℝ) < tautG := by
  refine lt_of_lt_of_le ?_ tautG_between.1
  have hp := Real.pi_pos
  have h1 : (π^(-(2/3):ℝ))^3 = 1/π^2 := by
    rw [← Real.rpow_mul_natCast hp.le, show (-(2/3):ℝ)*(3:ℕ) = -((2:ℕ):ℝ) by norm_num,
      Real.rpow_neg hp.le, Real.rpow_natCast, one_div]
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [h1, lt_div_iff₀ (by positivity)]
  have := Real.pi_lt_d4
  nlinarith

/-- **The string has more than 1.43 times the constant of the oracle, and less than the best
partition fixed before the data.** -/
theorem tautG_ratio : 1.43*sharpC < tautG ∧ tautG < classicalK := by
  refine ⟨?_, classicalK_eq ▸ tautG_between.2⟩
  have h1 := BrownianRange.sharpC_between.2
  have h2 := tautG_gt
  norm_num at *
  linarith

/-- **The taut string against the two oracles.** One measurable rule H, the taut string histogram
of every sample without ties for large n, has for every density in H¹[0,1] that is piecewise
monotone and not uniform, and for large n, more than 1.43 times the risk of the best histogram for
the sample, and a smaller risk than every partition fixed before the data. -/
theorem string_between {ε : ℕ → ℝ} (hε : Radius ε) : ∃ H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ,
    (∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Function.Injective X → (∀ i, X i ∈ Ioo (0:ℝ) 1) →
      ∃ B v, IsString X (ε n) B v ∧ tautHist X B v = H n X) ∧
    ∀ f, H1Density f → PiecewiseMonotone f → (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → ∀ᶠ n in atTop,
      1.43 * (∫ X, oracleLoss f X ∂sampleLaw f n) <
        ∫ X, (∫ x in (0:ℝ)..1, (H n X x - f x)^2) ∂sampleLaw f n ∧
      ∫ X, (∫ x in (0:ℝ)..1, (H n X x - f x)^2) ∂sampleLaw f n < fixedRisk f n := by
  obtain ⟨S, H, -, -, h, hr⟩ := taut_string_rule hε
  refine ⟨H, h.mono fun n h1 X h2 h3 => ?_, fun f hf hm hne => ?_⟩
  · obtain ⟨B, v, h4, -, h5⟩ := h1 X h2 h3
    exact ⟨B, v, h4, h5⟩
  have hJ := J_pos hf hne
  have h1 := (hr f hf hm).1
  have h2 := (oracle_tendsto hf).const_mul 1.43
  have h3 := fixed_tendsto hf
  have a1 : 1.43 * (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) <
      tautG * roughness f := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right tautG_ratio.1 hJ
  have a2 : tautG * roughness f <
      3 / (2 * (6:ℝ)^(1/3:ℝ)) * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) :=
    mul_lt_mul_of_pos_right tautG_ratio.2 hJ
  filter_upwards [h2.eventually_lt h1 a1, h1.eventually_lt h3 a2, eventually_gt_atTop 0]
    with n b1 b2 hn
  have hn' : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  constructor
  · refine lt_of_mul_lt_mul_left ?_ hn'.le
    linarith
  · exact lt_of_mul_lt_mul_left b2 hn'.le

end OracleCount.TautRange
