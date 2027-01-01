import CountCurve.Chord
import CountCurve.TopMean
import CountCurve.Meet

/-! # Bins of 180 times the least width lose less than bins of the least width

For f = 1/2 + x and n^(1/3) w → c ≤ 1/25 the limiting loss at k w = 1/180 is at most 0.91, in units
of 1/(n w). With the largest number of bins it is at least 1. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

/-- The density 1/2 + x. -/
abbrev lin : ℝ → ℝ := fun x => 1/2 + x

theorem ext_lin {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : ext lin y = 1/2 + y := by
  rw [ext_eq hy]

theorem der_lin (y : ℝ) : der lin y = 1 := by
  unfold der
  have h : HasDerivAt lin 1 (clip01 y) := by
    change HasDerivAt (fun x : ℝ => 1/2 + x) 1 _
    exact (hasDerivAt_id (clip01 y)).const_add (1/2:ℝ)
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ (clip_mem y))

theorem slope_lin {c : ℝ} (hc : 0 < c) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    ext lin y*sl lin c y^2 = c^3 ∧ ext lin y*|sl lin c y| ≤ √(c^3)*(3/4 + y/2) := by
  have e := ext_lin hy
  have h0 : 0 < 1/2 + y := by linarith [hy.1]
  have h1 : sl lin c y = √(c^3)/√(1/2+y) := by
    rw [sl, der_lin, mul_one, e, Real.sqrt_div (by positivity)]
  have h2 : 0 < √(1/2+y) := Real.sqrt_pos.2 h0
  have h3 : √(1/2+y)^2 = 1/2+y := Real.sq_sqrt h0.le
  have h4 : √(c^3)^2 = c^3 := Real.sq_sqrt (by positivity)
  rw [e, h1]
  constructor
  · rw [div_pow, h3, h4, mul_div_cancel₀ _ h0.ne']
  · rw [abs_of_nonneg (by positivity)]
    have h5 : (1/2+y)*(√(c^3)/√(1/2+y)) = √(c^3)*√(1/2+y) := by
      nth_rewrite 1 [← h3]; field_simp
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (√(1/2+y)-1)]

/-- **The loss at k w = 1/180.** -/
theorem lin_dual {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/25) {D S : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1/100) (H : Dual (sl lin c) (ext lin) D S 180 63 ε) : D (1/180) ≤ 0.91 := by
  obtain ⟨J, hJ, hdv, H⟩ := H
  obtain ⟨p, q, hq, hq', hS, hD, hmax, -⟩ := H (1/180) (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨m, M, Θ, P⟩ := exists_profile linear_density.1 c
  have hc3 : c^3 ≤ (1/25)^3 := pow_le_pow_left₀ hc.le hc' 3
  have hr : √(c^3) ≤ 1/125 := by
    rw [show (1/125:ℝ) = √((1/125)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (hc3.trans_eq (by norm_num))
  have hint : ∀ a b : ℝ, ∫ y in (0:ℝ)..1, (a + b*y) = a + b/2 := fun a b => by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_id]
    simp; ring
  have hF : ∫ y in (0:ℝ)..1, ext lin y = 1 := by
    rw [intervalIntegral.integral_congr (g := fun y => 1/2 + 1*y) fun y hy => by
      rw [uIcc_of_le zero_le_one] at hy
      simp only [ext_lin hy, one_mul], hint]
    norm_num
  have up := P.curveAt_even (L := 180) (by norm_num) hJ hdv p (b := c^3)
    (fun y hy => (slope_lin hc y hy).1.le) hF
  have hκ : ∫ y in (0:ℝ)..1, ext lin y*(0.1266 + 19*|sl lin c y|) ≤ 0.2787 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((P.height_cont.mul (continuous_const.add
        (P.slope_cont.abs.const_smul (19:ℝ)))).intervalIntegrable 0 1)
      (g := fun y => (0.1266*(1/2) + 19/125*(3/4)) + (0.1266 + 19/125*(1/2))*y)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => by
        have h1 := (slope_lin hc y hy).2
        have h2 := mul_le_mul_of_nonneg_right hr (show 0 ≤ 3/4 + y/2 by linarith [hy.1])
        have h3 := ext_lin hy
        change ext lin y*(0.1266 + 19*|sl lin c y|) ≤ _
        rw [mul_add]
        rw [h3] at h1 ⊢
        linarith
    rw [hint] at h
    refine h.trans (by norm_num)
  have low := P.curveAt_chord (J := J) hJ hq (by linarith) p 63 (fun y hy => by
    rw [ext_lin hy, le_div_iff₀ (by linarith [hy.1])]; nlinarith [hy.2]) hκ
  have hs : 0 < 9/10 + q := by linarith
  set s := (9/10*p + q*63)/(9/10+q) with hsd
  have hmem : s ∈ uIcc p 63 := by
    have e : s = (9/10/(9/10+q))•p + (q/(9/10+q))•(63:ℝ) := by
      rw [hsd]; simp only [smul_eq_mul]; field_simp
    rw [e, ← segment_eq_uIcc]
    exact ⟨_, _, by positivity, by positivity, by field_simp, rfl⟩
  have top := mul_le_mul_of_nonneg_left (hmax s hmem) hs.le
  have e1 : (9/10+q)*s = 9/10*p + q*63 := by rw [hsd]; field_simp
  have e2 : curveAt (sl lin c) (ext lin) p q J =
      curveAt (sl lin c) (ext lin) p 0 J + q*D (1/180) := by rw [hD]; field_simp; ring
  have e3 : S (1/180) ≤ 0.1673 := by
    rw [hS]; norm_num at up ⊢; linarith
  rw [e2] at low
  have e4 : curveAt (sl lin c) (ext lin) p 0 J = S (1/180) + p/180 := by rw [hS]; ring
  rw [e4] at low
  have key : q*(9/10*D (1/180)) ≤ q*(S (1/180) + 0.2787 + 63/180 + 2*ε) := by
    have : (9/10+q)*(ε*q) ≤ q*(2*ε) := by nlinarith [mul_pos hε hq]
    linarith
  have := le_of_mul_le_mul_left key hq
  linarith

end OracleCount.CountCurve
