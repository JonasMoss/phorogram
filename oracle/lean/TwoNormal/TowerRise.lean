module

public import TwoNormal.Interface
import Mathlib.Tactic

/-!
# A smooth step

`rise` is a smooth function that is 0 up to 0 and 1 from 1 on. Between 0 and 1 its slope is
positive. It is convex on [0,1/2] and concave on [1/2,1].
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins

variable {x : ℝ}

/-- The slope of the step, up to a constant. -/
def hump (x : ℝ) : ℝ := expNegInvGlue x * expNegInvGlue (1 - x)

theorem hump_smooth : ContDiff ℝ ∞ hump :=
  (expNegInvGlue.contDiff).mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem hump_nonneg (x : ℝ) : 0 ≤ hump x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem hump_pos (h : x ∈ Ioo (0 : ℝ) 1) : 0 < hump x :=
  mul_pos (expNegInvGlue.pos_of_pos h.1) (expNegInvGlue.pos_of_pos (sub_pos.2 h.2))

theorem hump_zero (h : x ∉ Ioo (0 : ℝ) 1) : hump x = 0 := by
  rcases le_or_gt x 0 with h1 | h1
  · rw [hump, expNegInvGlue.zero_of_nonpos h1, zero_mul]
  · rw [hump, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 fun h2 => h ⟨h1, h2⟩)), mul_zero]

theorem hump_eq (h : x ∈ Ioo (0 : ℝ) 1) : hump x = Bumps.core x := by
  rw [hump, Bumps.core, expNegInvGlue, expNegInvGlue, ite_eq_right (not_le.2 h.1),
    ite_eq_right (not_le.2 (sub_pos.2 h.2)), ← Real.exp_add, ← sub_eq_add_neg]

theorem hump_deriv (h : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt hump (hump x * (1 - 2 * x) / (x * (1 - x)) ^ 2) x := by
  rw [hump_eq h]
  exact (Bumps.core_deriv h).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun y hy => hump_eq hy)

theorem hump_mono : MonotoneOn hump (Ioo 0 (1 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hump_smooth.continuous.continuousOn
    (hump_smooth.differentiable (by simp)).differentiableOn fun x hx => ?_
  rw [interior_Ioo] at hx
  have h1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  rw [(hump_deriv h1).deriv]
  exact div_nonneg (mul_nonneg (hump_nonneg x) (by linarith [hx.2])) (sq_nonneg _)

theorem hump_anti : AntitoneOn hump (Ioo (1 / 2) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hump_smooth.continuous.continuousOn
    (hump_smooth.differentiable (by simp)).differentiableOn fun x hx => ?_
  rw [interior_Ioo] at hx
  have h1 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  rw [(hump_deriv h1).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (hump_nonneg x) (by linarith [hx.1])) (sq_nonneg _)

theorem hump_int (a b : ℝ) : IntervalIntegrable hump volume a b :=
  hump_smooth.continuous.intervalIntegrable _ _

/-- The whole mass. -/
def humpMass : ℝ := ∫ t in (0 : ℝ)..1, hump t

theorem humpMass_pos : 0 < humpMass :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hump_int _ _) (fun _ h => hump_pos h) one_pos

/-- The smooth step. -/
def rise (x : ℝ) : ℝ := (∫ t in (0 : ℝ)..x, hump t) / humpMass

theorem rise_deriv (x : ℝ) : HasDerivAt rise (hump x / humpMass) x :=
  (intervalIntegral.integral_hasDerivAt_right (hump_int _ _)
    (hump_smooth.continuous.stronglyMeasurableAtFilter _ _)
    hump_smooth.continuous.continuousAt).div_const _

theorem rise_smooth : ContDiff ℝ ∞ rise := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (rise_deriv x).differentiableAt, ?_⟩
  rw [show deriv rise = fun x => hump x / humpMass from funext fun x => (rise_deriv x).deriv]
  exact hump_smooth.div_const _

theorem rise_mono : Monotone rise :=
  monotone_of_deriv_nonneg (fun x => (rise_deriv x).differentiableAt) fun x => by
    rw [(rise_deriv x).deriv]; exact div_nonneg (hump_nonneg x) humpMass_pos.le

theorem rise_zero (h : x ≤ 0) : rise x = 0 := by
  rw [rise, intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => hump_zero fun h' => by
    rw [uIcc_of_ge h] at ht; exact ht.2.not_gt h'.1]
  simp

theorem rise_one (h : 1 ≤ x) : rise x = 1 := by
  have h1 : ∫ t in (1 : ℝ)..x, hump t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => hump_zero fun h' => by
      rw [uIcc_of_le h] at ht; exact ht.1.not_gt h'.2]
    simp
  rw [rise, ← intervalIntegral.integral_add_adjacent_intervals (hump_int 0 1) (hump_int 1 x), h1,
    add_zero]
  exact div_self humpMass_pos.ne'

theorem rise_nonneg (x : ℝ) : 0 ≤ rise x := by
  rcases le_total x 0 with h | h
  · exact (rise_zero h).ge
  · exact (rise_zero le_rfl).ge.trans (rise_mono h)

theorem rise_le (x : ℝ) : rise x ≤ 1 := by
  rcases le_total 1 x with h | h
  · exact (rise_one h).le
  · exact (rise_mono h).trans (rise_one le_rfl).le

theorem rise_convex : ConvexOn ℝ (Ioo 0 (1 / 2)) rise := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo _ _) rise_smooth.continuous.continuousOn
    (rise_smooth.differentiable (by simp)).differentiableOn ?_
  rw [interior_Ioo, show deriv rise = fun x => hump x / humpMass from
    funext fun x => (rise_deriv x).deriv]
  exact fun x hx y hy hxy => div_le_div_of_nonneg_right (hump_mono hx hy hxy) humpMass_pos.le

theorem rise_concave : ConcaveOn ℝ (Ioo (1 / 2) 1) rise := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioo _ _) rise_smooth.continuous.continuousOn
    (rise_smooth.differentiable (by simp)).differentiableOn ?_
  rw [interior_Ioo, show deriv rise = fun x => hump x / humpMass from
    funext fun x => (rise_deriv x).deriv]
  exact fun x hx y hy hxy => div_le_div_of_nonneg_right (hump_anti hx hy hxy) humpMass_pos.le

end TwoNormal
