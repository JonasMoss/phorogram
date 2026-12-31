module

public import BrownianRange.Split
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Two double integrals

`cub_int` is the exact mean of (x^{2/3}+y^{2/3})³ for two exponential variables. `smaller_int` bounds
the mean of the smaller of the two signs from below. -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

/-! ### Upper bound: moments of -log u -/

private def lg (s u : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((-Real.log u)^s)

private theorem lg_meas (s : ℝ) : Measurable (lg s) := by unfold lg; fun_prop

private theorem lg_int {s : ℝ} (hs : -1 < s) :
    ∫⁻ u in Ioo (0:ℝ) 1, lg s u = ENNReal.ofReal (Real.Gamma (s+1)) := by
  have hi : (fun x : ℝ => exp (-x)) '' Ioi 0 = Ioo 0 1 := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨exp_pos _, by simpa using hx⟩
    · intro hu
      exact ⟨-Real.log u, by simpa using Real.log_neg hu.1 hu.2, by simp [Real.exp_log hu.1]⟩
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  rw [← hi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ y _ h => by simpa using h),
    Real.Gamma_eq_integral (by linarith), ofReal_integral_eq_lintegral_ofReal
      (Real.GammaIntegral_convergent (by linarith))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have : (0:ℝ) < x := hx
          positivity)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [lg, Real.log_exp, neg_neg, abs_neg, abs_of_pos (exp_pos _), add_sub_cancel_right]
  rw [← ENNReal.ofReal_mul (exp_pos _).le]

/-- (x^{2/3} + y^{2/3})³ for x = -log u and y = -log v. -/
def cub (u v : ℝ) : ℝ := ((-Real.log u)^(2/3:ℝ) + (-Real.log v)^(2/3:ℝ))^3

theorem cub_int : ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (cub u v) =
    ENNReal.ofReal (4 + 6*(Real.Gamma (7/3) * Real.Gamma (5/3))) := by
  have h (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) : ENNReal.ofReal (cub u v) =
      lg 2 u + (lg 2 v + (3 * lg (2/3) v * lg (4/3) u + 3 * lg (4/3) v * lg (2/3) u)) := by
    have hx : 0 ≤ -Real.log u := (neg_pos.2 (Real.log_neg hu.1 hu.2)).le
    have hy : 0 ≤ -Real.log v := (neg_pos.2 (Real.log_neg hv.1 hv.2)).le
    have p3 {x : ℝ} (hx : 0 ≤ x) : (x^(2/3:ℝ))^3 = x^(2:ℝ) := by
      rw [← Real.rpow_mul_natCast hx]; norm_num
    have p2 {x : ℝ} (hx : 0 ≤ x) : (x^(2/3:ℝ))^2 = x^(4/3:ℝ) := by
      rw [← Real.rpow_mul_natCast hx]; norm_num
    have h3 : (3:ℝ≥0∞) = ENNReal.ofReal 3 := by simp
    unfold lg cub
    rw [← p3 hx, ← p3 hy, ← p2 hx, ← p2 hy]
    have hx' := Real.rpow_nonneg hx (2/3)
    have hy' := Real.rpow_nonneg hy (2/3)
    generalize (-Real.log u)^(2/3:ℝ) = x at *
    generalize (-Real.log v)^(2/3:ℝ) = y at *
    rw [h3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have m := lg_meas
  have hv (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (cub u v) =
      ENNReal.ofReal (Real.Gamma 3) + (lg 2 v + (3 * ENNReal.ofReal (Real.Gamma (7/3)) * lg (2/3) v +
        3 * ENNReal.ofReal (Real.Gamma (5/3)) * lg (4/3) v)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu => h u v hu hv,
      lintegral_add_left (m 2), lintegral_add_left measurable_const,
      lintegral_add_left ((m _).const_mul _), lintegral_const_mul _ (m _), lintegral_const_mul _ (m _),
      lg_int (by norm_num), lg_int (by norm_num), lg_int (by norm_num), setLIntegral_const,
      Real.volume_Ioo]
    norm_num
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hv, lintegral_add_left measurable_const,
    lintegral_add_left (m 2), lintegral_add_left ((m _).const_mul _),
    lintegral_const_mul _ (m _), lintegral_const_mul _ (m _),
    lg_int (by norm_num), lg_int (by norm_num), lg_int (by norm_num), setLIntegral_const,
    Real.volume_Ioo]
  have g3 : Real.Gamma 3 = 2 := by
    have := Real.Gamma_nat_eq_factorial 2
    rw [show (3:ℝ) = (2:ℕ) + 1 by norm_num, this]; norm_num [Nat.factorial]
  have g1 : 0 ≤ Real.Gamma (7/3) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have g2 : 0 ≤ Real.Gamma (5/3) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have h3 : (3:ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  norm_num only [sub_zero, ENNReal.ofReal_one, mul_one]
  rw [g3, h3]
  generalize Real.Gamma (7/3) = x at *
  generalize Real.Gamma (5/3) = y at *
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem gamma_prod : Real.Gamma (7/3) * Real.Gamma (5/3) < 1.07486 := by
  have h1 : Real.Gamma (7/3) = 4/3 * (1/3 * Real.Gamma (1/3)) := by
    rw [show (7/3:ℝ) = 4/3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (4/3:ℝ) = 1/3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h2 : Real.Gamma (5/3) = 2/3 * Real.Gamma (2/3) := by
    rw [show (5/3:ℝ) = 2/3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h3 := Real.Gamma_mul_Gamma_one_sub (1/3)
  rw [show (1:ℝ) - 1/3 = 2/3 by norm_num, show π * (1/3) = π/3 by ring, Real.sin_pi_div_three] at h3
  have h4 : Real.Gamma (7/3) * Real.Gamma (5/3) = 8/27 * (π / (√3/2)) := by
    rw [h1, h2, ← h3]; ring
  have h5 : (1.73205:ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [h4, div_div_eq_mul_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
  have := Real.pi_lt_d4
  nlinarith

/-! ### Lower bound for the smaller sign -/

/-- Four terms of -log(1-s). -/
def ser (s : ℝ) : ℝ := s + s^2/2 + s^3/3 + s^4/4

theorem ser_le {s : ℝ} (hs : 0 ≤ s) (h1 : s < 1) : ser s ≤ -Real.log (1-s) := by
  have h : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt (fun s => -Real.log (1-s) - ser s)
      (1/(1-x) - (1 + x + x^2 + x^3)) x := fun x hx => by
    have h1 : HasDerivAt (fun s : ℝ => 1-s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have h2 := (h1.log (by linarith [hx.2])).neg
    have p (n : ℕ) := hasDerivAt_pow n x
    have h3 := (((hasDerivAt_id x).add ((p 2).div_const 2)).add ((p 3).div_const 3)).add
      ((p 4).div_const 4)
    refine (h2.sub h3).congr_deriv ?_
    have : 1 - x ≠ 0 := by linarith [hx.2]
    push_cast; field_simp
  have hm : MonotoneOn (fun s => -Real.log (1-s) - ser s) (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx := interior_subset hx
    rw [(h x hx).deriv, sub_nonneg, le_div_iff₀ (by linarith [hx.2])]
    have := pow_nonneg hx.1 4
    nlinarith
  have := hm (left_mem_Ico.2 one_pos) ⟨hs, h1⟩ hs
  simp [ser] at this
  unfold ser; linarith

/-- One quarter of X² + Y² + 6XY with X, Y the series at s, t. -/
def low (s t : ℝ) : ℝ := (ser s^2 + ser t^2 + 6*(ser s * ser t))/4

/-- The lower bound for the smaller sign. -/
def smaller (u v : ℝ) : ℝ := if u < 1-v then low u v else low (1-u) (1-v)

private def inner (v : ℝ) : ℝ := -13*v^9/360 + 91*v^8/960 - 1037*v^7/2520 + 521*v^6/720 -
  87*v^5/80 + 781*v^4/720 - 43*v^3/80 - 23*v^2/120 + 331*v/2880 + 1241/5040

theorem low_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ low s t := by
  unfold low ser; positivity

private theorem low_int (v : ℝ) : ∫ s in (0:ℝ)..(1-v), low s v = inner v := by
  have h (s : ℝ) : HasDerivAt (fun s => ((s^9/144 + s^8/48 + 13*s^7/252 + 5*s^6/36 + 11*s^5/60 +
      s^4/4 + s^3/3) + ser v^2*s + 6*(s^5/20 + s^4/12 + s^3/6 + s^2/2)*ser v)/4) (low s v) s := by
    have p (n : ℕ) := hasDerivAt_pow n s
    have h1 := (((((((p 9).div_const 144).add ((p 8).div_const 48)).add
      (((p 7).const_mul 13).div_const 252)).add (((p 6).const_mul 5).div_const 36)).add
      (((p 5).const_mul 11).div_const 60)).add ((p 4).div_const 4)).add ((p 3).div_const 3)
    have h2 := ((((p 5).div_const 20).add ((p 4).div_const 12)).add ((p 3).div_const 6)).add
      ((p 2).div_const 2)
    refine (((h1.add ((hasDerivAt_id s).const_mul (ser v^2))).add
      ((h2.const_mul 6).mul_const (ser v))).div_const 4).congr_deriv ?_
    unfold low
    generalize ser v = y
    unfold ser
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (Continuous.intervalIntegrable (by unfold low ser; fun_prop) _ _)]
  unfold ser inner; ring

private theorem inner_int : ∫ v in (0:ℝ)..1, inner v = 120949/604800 := by
  have h (v : ℝ) : HasDerivAt (fun v => -13*v^10/3600 + 91*v^9/8640 - 1037*v^8/20160 +
      521*v^7/5040 - 29*v^6/160 + 781*v^5/3600 - 43*v^4/320 - 23*v^3/360 + 331*v^2/5760 +
      1241*v/5040) (inner v) v := by
    have p (n : ℕ) (a b : ℝ) := ((hasDerivAt_pow n v).const_mul a).div_const b
    refine ((((((((((p 10 (-13) 3600).add (p 9 91 8640)).sub (p 8 1037 20160)).add
      (p 7 521 5040)).sub (p 6 29 160)).add (p 5 781 3600)).sub (p 4 43 320)).sub
      (p 3 23 360)).add (p 2 331 5760)).add
      (((hasDerivAt_id v).const_mul 1241).div_const 5040)).congr_deriv ?_
    unfold inner; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
    (Continuous.intervalIntegrable (by unfold inner; fun_prop) _ _)]
  norm_num

private theorem ofReal_ii {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using h0 x hx)]

private theorem inner_nonneg {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ inner v := by
  rw [← low_int]
  exact intervalIntegral.integral_nonneg (by linarith [hv.2]) fun s hs => low_nonneg hs.1 hv.1.le

theorem smaller_int : ENNReal.ofReal (120949/302400) ≤
    ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (smaller u v) := by
  have hc : Continuous inner := by unfold inner; fun_prop
  have hl (t : ℝ) : Continuous fun s => low s t := by unfold low ser; fun_prop
  have h1 : ENNReal.ofReal (120949/302400) =
      ∫⁻ v in Ioo (0:ℝ) 1, ENNReal.ofReal (inner v + inner (1-v)) := by
    rw [ofReal_ii (by fun_prop) zero_le_one fun v hv => add_nonneg (inner_nonneg hv)
      (inner_nonneg ⟨by linarith [hv.2], by linarith [hv.1]⟩),
      intervalIntegral.integral_add (hc.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_comp_sub_left (fun v => inner v), sub_self, sub_zero, inner_int]
    norm_num
  rw [h1]
  refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
  have hd : Disjoint (Ioo (0:ℝ) (1-v)) (Ioo (1-v) 1) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  have hs : Ioo (0:ℝ) (1-v) ∪ Ioo (1-v) 1 ⊆ Ioo 0 1 :=
    union_subset (Ioo_subset_Ioo_right (by linarith [hv.1])) (Ioo_subset_Ioo_left (by linarith [hv.2]))
  refine le_trans ?_ (lintegral_mono_set hs)
  rw [lintegral_union measurableSet_Ioo hd,
    ENNReal.ofReal_add (inner_nonneg hv) (inner_nonneg ⟨by linarith [hv.2], by linarith [hv.1]⟩)]
  refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
  · rw [← low_int, ← ofReal_ii (hl v) (by linarith [hv.2]) fun s hs => low_nonneg hs.1.le hv.1.le]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [smaller, ite_eq_left hu.2]
  · have h2 : inner (1-v) = ∫ u in (1-v)..1, low (1-u) (1-v) := by
      rw [intervalIntegral.integral_comp_sub_left (fun s => low s (1-v)), sub_self,
        show 1-(1-v) = v by ring, ← low_int (1-v), show 1-(1-v) = v by ring]
    have hc2 : Continuous fun u => low (1-u) (1-v) := by unfold low ser; fun_prop
    rw [h2, ← ofReal_ii hc2 (by linarith [hv.1])
      fun s hs => low_nonneg (by linarith [hs.2]) (by linarith [hv.2])]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [smaller, ite_eq_right (not_lt.2 hu.1.le)]

end OracleCount.BrownianRange
