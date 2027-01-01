import Survey.RoughClass
import ClassRisk.Many

/-! # No estimator is better than n^(-2/3) on a class of rough densities

The densities are 1 with small smooth waves, one unknown sign in each of about n^(1/3) cells. Their slopes are bounded, so
they have V_p(f) ≤ v for every p > 0 at once, and f is as near to 1 as we like. -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace Survey
open OracleCount OracleCount.RoughRisk OracleCount.JumpRisk OracleCount.ClassRisk

variable {p M v L : ℝ} {f : ℝ → ℝ}

/-- A density with slopes at most L has V_p(f) ≤ L^p. -/
theorem roughLE_of_lip (h : BDens f M) (hL : 0 ≤ L) (hp : 0 < p)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → |f y - f x| ≤ L * (y-x)) : RoughLE f p (L^p) := by
  intro F hF
  have key (I) (hI : I ∈ F) : (SharpRisk.bias f I.1 I.2 / (I.2-I.1))^(p/2) * (I.2-I.1)^(1-p) ≤ L^p * (I.2-I.1) := by
    obtain ⟨i0, i1, i2⟩ := hF.sub I hI
    have hs := sub_pos.mpr i1
    have b0 := SharpRisk.bias_nonneg (f := f) i1.le
    have b1 : SharpRisk.bias f I.1 I.2 / (I.2-I.1) ≤ (L*(I.2-I.1))^2 := bias_div_le h i1 fun y hy => by
      refine sq_le_sq' ?_ ?_ <;> have := abs_le.mp (hl I.1 y i0 hy.1) <;>
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 I.1) hL <;> linarith
    calc _ ≤ ((L*(I.2-I.1))^2)^(p/2) * (I.2-I.1)^(1-p) := by gcongr
      _ = L^p * ((I.2-I.1)^p * (I.2-I.1)^(1-p)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow hL hs.le]
          rw [show ((2:ℕ):ℝ)*(p/2) = p by push_cast; ring, mul_assoc]
      _ = _ := by rw [← Real.rpow_add hs]; simp
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  have := hF.len_le (c := 0) (e := 1) (fun I hI => ⟨(hF.sub I hI).1, (hF.sub I hI).2.2⟩) zero_le_one
  rw [sub_zero] at this
  exact mul_le_of_le_one_right (by positivity) this

/-- **No estimator is better than n^(-2/3).** Let p > 0, M > 1 and v > 0. There is c > 0 such that for every n ≥ 1 every
estimator has a density f with f ≤ M and V_p(f) ≤ v at which its mean loss is at least c n^(-2/3). An estimator is any
measurable function of the sample and the place. -/
theorem class_lower (hp : 0 < p) (hM : 1 < M) (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Sample n → ℝ → ℝ, Measurable (uncurry h) →
      ∃ f, RoughClass p M v f ∧ ENNReal.ofReal (c * (n:ℝ)^(-(2/3:ℝ))) ≤
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h X x - f x)^2)) ∂samples f n := by
  have hpi := Real.pi_pos
  have hk := kap_pos
  set b := min (min (1/2) (M-1)) (v^(1/p)/(2*Real.pi)) with hb
  have b0 : 0 < b := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have b1 : b ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : b ≤ M-1 := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : 2*Real.pi*b ≤ v^(1/p) := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_right (min (1/2) (M-1)) (v^(1/p)/(2*Real.pi))); linarith
  refine ⟨kap*(b/2)^2/2, by positivity, fun n hn est hest => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set y := (n:ℝ)^(1/3:ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hn1 (by norm_num)
  have y3 : y^3 = n := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have y2 : (n:ℝ)^(-(2/3:ℝ)) = 1/y^2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div, ← Real.rpow_neg hn0.le]; norm_num
  set m := ⌈y⌉₊
  have hmy : y ≤ m := Nat.le_ceil y
  have hm2 : (m:ℝ) ≤ 2*y := by have := Nat.ceil_lt_add_one (zero_le_one.trans hy1); linarith
  have hm1 : (1:ℝ) ≤ m := hy1.trans hmy
  have hm0 : (0:ℝ) < m := by linarith
  have hmp : 0 < m := by exact_mod_cast hm0
  have ab : b/m ≤ b := div_le_self b0.le hm1
  obtain ⟨θ, h⟩ := signs (n := n) (a := b/m) hmp (by positivity) (ab.trans b1) (by
    have h1 : (n:ℝ) ≤ (m:ℝ)^3 := by rw [← y3]; gcongr
    have h2 : b^2 ≤ 1/4 := by nlinarith
    rw [show (n:ℝ) * (2*(b/m)^2/m) = 2*b^2*n/(m:ℝ)^3 by field_simp, div_le_one (by positivity)]
    nlinarith) hest
  have hn' (x : ℝ) := abs_le.mp (wave_near (m := m) (sgn_abs θ) (by positivity : 0 ≤ b/m) x)
  have hB : BDens (wave m (b/m) (sgn θ)) M := ⟨wave_meas, fun x => by linarith [(hn' x).1],
    fun x => by linarith [(hn' x).2], wave_mass hmp (sgn_abs θ)⟩
  refine ⟨_, .of hB fun F hF => (roughLE_of_lip hB (L := 2*Real.pi*b) (by positivity) hp (fun x z hx hxz => ?_) F hF).trans ?_, ?_⟩
  · rw [wave, wave, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    have := signed_lip (sgn_abs θ) (mul_nonneg hm0.le hx) (mul_le_mul_of_nonneg_left hxz hm0.le)
    calc _ ≤ b/m * (2*Real.pi*(m*z-m*x)) := by gcongr
      _ = _ := by field_simp
  · calc _ ≤ (v^(1/p))^p := by gcongr
      _ = v := by rw [← Real.rpow_mul hv.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  · simp only [samples_eq, unit_eq]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    rw [y2]
    calc kap*(b/2)^2/2 * (1/y^2) = kap*(b/(2*y))^2/2 := by field_simp
      _ ≤ _ := by gcongr

end Survey
