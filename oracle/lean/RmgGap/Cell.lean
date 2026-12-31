import HistogramAIC.LikelihoodBias

/-! # The bias of one bin for f = 1/2 + x

With mean height g and width w the population loss of one bin is w³/(24 g), up to a relative
error w². -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.RmgGap
open HistogramAIC.LikelihoodPilot.Search.Mean.Grid

/-- The population loss of one bin with the best height. -/
def cell (l r : ℝ) := (∫ x in Ioc l r, entropy x) - best l r

/-- The loss of a bin with mean height one and half width t. -/
def bump (t : ℝ) :=
  ((1+t)^2*Real.log (1+t) - (1-t)^2*Real.log (1-t))/2 - t

theorem bump_deriv {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasDerivAt bump ((1+t)*Real.log (1+t) + (1-t)*Real.log (1-t)) t := by
  have a := (hasDerivAt_id' t).const_add 1
  have b := (hasDerivAt_id' t).const_sub 1
  have ha : 1+t ≠ 0 := by linarith
  have hb : 1-t ≠ 0 := by linarith
  refine ((((a.pow 2).mul (a.log ha)).sub ((b.pow 2).mul (b.log hb))).div_const 2).sub
    (hasDerivAt_id' t) |>.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem slope_deriv {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasDerivAt (fun t => (1+t)*Real.log (1+t) + (1-t)*Real.log (1-t))
      (Real.log (1+t) - Real.log (1-t)) t := by
  have a := (hasDerivAt_id' t).const_add 1
  have b := (hasDerivAt_id' t).const_sub 1
  have ha : 1+t ≠ 0 := by linarith
  have hb : 1-t ≠ 0 := by linarith
  convert (a.mul (a.log ha)).add (b.mul (b.log hb)) using 1
  field_simp
  ring

/-- A function that starts at zero with nonnegative slope is nonnegative. -/
theorem nonneg_of_slope {F F' : ℝ → ℝ} {t : ℝ} (h0 : 0 ≤ t) (hF : F 0 = 0)
    (hd : ∀ x ∈ Icc 0 t, HasDerivAt F (F' x) x) (hp : ∀ x ∈ Icc 0 t, 0 ≤ F' x) : 0 ≤ F t := by
  have m : MonotoneOn F (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hp x (interior_subset hx)
  have := m ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  rwa [hF] at this

theorem bump_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : t^3/3 ≤ bump t := by
  have A : ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 ≤ (1+t)*Real.log (1+t) + (1-t)*Real.log (1-t) - t^2 := fun t h0 h1 =>
    nonneg_of_slope (F := fun t => (1+t)*Real.log (1+t) + (1-t)*Real.log (1-t) - t^2)
      (F' := fun t => Real.log (1+t) - Real.log (1-t) - 2*t) h0 (by simp)
      (fun x hx => by
        convert (slope_deriv hx.1 (hx.2.trans_lt h1)).sub (hasDerivAt_pow 2 x) using 1
        simp)
      fun x hx => by
        have := (log_bounds (x := 1-x) (y := 1+x) (by linarith [hx.2]) (by linarith [hx.1])).1
        linarith
  have := nonneg_of_slope (F := fun t => bump t - t^3/3)
    (F' := fun t => (1+t)*Real.log (1+t) + (1-t)*Real.log (1-t) - t^2) h0 (by simp [bump])
    (fun x hx => by
      convert (bump_deriv hx.1 (hx.2.trans_lt h1)).sub ((hasDerivAt_pow 3 x).div_const 3) using 1
      simp)
    fun x hx => A x hx.1 (hx.2.trans_lt h1)
  linarith

theorem bump_upper {t : ℝ} (h0 : 0 ≤ t) (h1 : 2*t^2 ≤ 1) : bump t ≤ t^3/3 + t^5/5 := by
  have lt : ∀ x : ℝ, 0 ≤ x → 2*x^2 ≤ 1 → x < 1 := fun x _ h => by nlinarith
  have A : ∀ t : ℝ, 0 ≤ t → 2*t^2 ≤ 1 →
      0 ≤ t^2 + t^4 - ((1+t)*Real.log (1+t) + (1-t)*Real.log (1-t)) := fun t h0 h1 =>
    nonneg_of_slope (F := fun t => t^2 + t^4 - ((1+t)*Real.log (1+t) + (1-t)*Real.log (1-t)))
      (F' := fun t => 2*t + 4*t^3 - (Real.log (1+t) - Real.log (1-t))) h0 (by simp)
      (fun x hx => by
        have hx2 : 2*x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
        convert ((hasDerivAt_pow 2 x).add (hasDerivAt_pow 4 x)).sub
          (slope_deriv hx.1 (lt x hx.1 hx2)) using 1
        simp)
      fun x hx => by
        have hx2 : 2*x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
        have hl := lt x hx.1 hx2
        have h := (log_bounds (x := 1-x) (y := 1+x) (by linarith) (by linarith [hx.1])).2
        have h2 : (1-x^2)*(Real.log (1+x) - Real.log (1-x)) ≤ 2*x := by linarith
        have h3 : 0 < 1-x^2 := by nlinarith
        have h4 : 2*x ≤ (1-x^2)*(2*x+4*x^3) := by
          have : 0 ≤ x^3*(1-2*x^2) := mul_nonneg (pow_nonneg hx.1 3) (by linarith)
          nlinarith
        linarith [le_of_mul_le_mul_left (h2.trans h4) h3]
  have := nonneg_of_slope (F := fun t => t^3/3 + t^5/5 - bump t)
    (F' := fun t => t^2 + t^4 - ((1+t)*Real.log (1+t) + (1-t)*Real.log (1-t))) h0 (by simp [bump])
    (fun x hx => by
      have hx2 : 2*x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
      convert (((hasDerivAt_pow 3 x).div_const 3).add ((hasDerivAt_pow 5 x).div_const 5)).sub
        (bump_deriv hx.1 (lt x hx.1 hx2)) using 1
      simp)
    fun x hx => A x hx.1 (by nlinarith [hx.1, hx.2])
  linarith

variable {l r : ℝ}

theorem entropy_integral (hl : 0 ≤ l) (h : l ≤ r) : (∫ x in Ioc l r, entropy x) =
    (density r^2/2*Real.log (density r) - 3/4*density r^2) -
      (density l^2/2*Real.log (density l) - 3/4*density l^2) := by
  rw [← intervalIntegral.integral_of_le h]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => density x^2/2*Real.log (density x) - 3/4*density x^2) (fun x hx => ?_) ?_
  · rw [uIcc_of_le h] at hx
    have hp : density x ≠ 0 := by unfold density; linarith [hx.1]
    have hd : HasDerivAt density 1 x := (hasDerivAt_id' x).const_add (1/2:ℝ)
    convert (((hd.pow 2).div_const 2).mul (hd.log hp)).sub ((hd.pow 2).const_mul (3/4)) using 1
    unfold entropy
    simp only [Pi.pow_apply]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    have hc : Continuous density := by unfold density; fun_prop
    rw [uIcc_of_le h]
    exact (hc.continuousOn.mul (hc.continuousOn.log fun x hx => by
      unfold density; linarith [hx.1])).sub hc.continuousOn

theorem cell_eq (hl : 0 ≤ l) (h : l ≤ r) :
    cell l r = avg l r^2*bump ((r-l)/(2*avg l r)) := by
  have hg := pos hl h
  have e1 : density r = avg l r*(1+(r-l)/(2*avg l r)) := by
    field_simp; unfold density avg; ring
  have e2 : density l = avg l r*(1-(r-l)/(2*avg l r)) := by
    field_simp; unfold density avg; ring
  have e3 : r-l = avg l r*(2*((r-l)/(2*avg l r))) := by field_simp
  have p1 : 0 < density r := by unfold density; linarith
  have p2 : 0 < density l := by unfold density; linarith
  unfold cell best trial
  rw [entropy_integral hl h, e1, e2]
  rw [e1] at p1
  rw [e2] at p2
  have q1 := (mul_pos_iff_of_pos_left hg).mp p1
  have q2 := (mul_pos_iff_of_pos_left hg).mp p2
  rw [Real.log_mul hg.ne' q1.ne', Real.log_mul hg.ne' q2.ne']
  generalize (r-l)/(2*avg l r) = t at *
  rw [e3]
  unfold bump
  ring

theorem cell_lower (hl : 0 ≤ l) (h : l ≤ r) : (r-l)^3/(24*avg l r) ≤ cell l r := by
  have hg := pos hl h
  have ht : (r-l)/(2*avg l r) < 1 := by rw [div_lt_one (by positivity)]; unfold avg; linarith
  rw [cell_eq hl h]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (bump_lower (div_nonneg (sub_nonneg.mpr h) (by positivity)) ht) (sq_nonneg _))
  field_simp; ring

theorem cell_close (hl : 0 ≤ l) (h : l ≤ r) (hw : r-l ≤ 1/2) :
    cell l r ≤ (r-l)^3/(24*avg l r)*(1+(r-l)^2) := by
  have hg := pos hl h
  have hw0 : 0 ≤ r-l := sub_nonneg.mpr h
  have hg2 : 1 ≤ 2*avg l r := by unfold avg; linarith
  have ht : (r-l)/(2*avg l r) ≤ r-l := div_le_self hw0 hg2
  have ht0 : 0 ≤ (r-l)/(2*avg l r) := by positivity
  rw [cell_eq hl h]
  refine (mul_le_mul_of_nonneg_left (bump_upper ht0 (by nlinarith)) (sq_nonneg _)).trans ?_
  have e : (r-l)^3/(24*avg l r) = avg l r^2*(((r-l)/(2*avg l r))^3/3) := by field_simp; ring
  rw [e]
  generalize (r-l)/(2*avg l r) = t at *
  have : t^5/5 ≤ t^3/3*(r-l)^2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2) (pow_nonneg ht0 3)
    nlinarith [pow_nonneg ht0 5]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (avg l r))]

end OracleCount.RmgGap
