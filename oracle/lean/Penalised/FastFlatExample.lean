module
public import Penalised.FastExample
public import Penalised.FastAttainedModel
import Mathlib.Tactic

/-! The jump at the critical price for densities with several slopes and flat pieces, and one
concrete density with a flat piece. See oracle/entries/width-and-price.md, section 2. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology MarkedPieces
open scoped Classical

variable {F : ℝ → ℝ} {D S : Bins} {l U : ℝ}

/-- **The jump at the critical price, with flat pieces.** The same limits as in `price_jump`, for
a density in H¹ with finitely many pieces, each flat or with slope bounded away from zero.
At least one piece has a slope. -/
theorem price_jump_pieces {α γ : ℝ} {w b : ℕ → ℝ} (hF : H1Density F) (P : Conditions F D S l U)
    (hS : S.Nonempty) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hw : Dense w) (hb : Margin w b) :
    Tendsto (scaledRisk F α γ w fun n => (1+b n)*gap w n) atTop (𝓝 (fastConst F γ)) ∧
    Tendsto (scaledRisk F α γ w fun n => (1-b n)*gap w n) atTop (𝓝 (3*fastConst F γ)) ∧
    (∀ q s : ℝ, 1/2 < q → q < 1 → 0 < s → 2*q-1 = s^3 →
      Tendsto (scaledRisk F α γ w fun n => q*gap w n) atTop (𝓝 (fastConst F γ*(s^2+2/s)))) ∧
    Tendsto (scaledRisk F α γ w fun _ => 0) atTop atTop ∧
    ∀ price : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ price n) → ∀ c < fastConst F γ,
      ∀ᶠ n in atTop, c < scaledRisk F α γ w price n := by
  obtain ⟨h⟩ := AttainedModel.build hF P hS hα
  change Model (ext F) (slope F) α _ at h
  simp only [← allocation_slope]
  refine ⟨h.estimator_uniform_power hγ hw hb,?_,fun q s hq hq' hs he => ?_,
    h.zero_price hw hγ,fun price hp c hc => h.estimator_floor hw hγ hp hc⟩
  · rw [← mul_div_assoc]
    exact h.estimator_moving hw hγ hb hw.uniform_mix fun _ => rfl
  · exact h.estimator_subcritical hw hγ hq hq' hs he tendsto_const_nhds hw.uniform_mix fun _ => rfl

/-- The density 3/4 on [0,1/2] and 2x - 1/4 on [1/2,1]. -/
def flatLine (x : ℝ) : ℝ := 3/4 + max 0 (2*x-1)

theorem flatLine_lip (x y : ℝ) : |flatLine x - flatLine y| ≤ 2*|x-y| := by
  unfold flatLine
  rw [add_sub_add_left_eq_sub]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [show 2*x-1-(2*y-1) = 2*(x-y) by ring,abs_mul,abs_two]

theorem flatLine_left {x : ℝ} (h : x < 1/2) : HasDerivAt flatLine 0 x := by
  refine (hasDerivAt_const x (3/4:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with y hy
  have : y < 1/2 := hy
  rw [flatLine,max_eq_left (by linarith),add_zero]

theorem flatLine_right {x : ℝ} (h : 1/2 < x) : HasDerivAt flatLine 2 x := by
  have h1 : HasDerivAt (fun y : ℝ => 2*y-1/4) 2 x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).sub_const (1/4:ℝ)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with y hy
  have : 1/2 < y := hy
  rw [flatLine,max_eq_right (by linarith)]
  ring

theorem flatLine_cont : Continuous flatLine := by unfold flatLine; fun_prop

/-- One flat piece and one slope. -/
theorem flatLine_pieces : H1Density flatLine ∧
    Conditions flatLine {(0,1/2),(1/2,1)} {(1/2,1)} (3/4) (7/4) := by
  have hlip : LipschitzWith 2 flatLine := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_ofNat] using flatLine_lip x y
  have hd (x : ℝ) : |deriv flatLine x| ≤ 2 := by
    simpa using norm_deriv_le_of_lipschitz (x₀ := x) hlip
  have hf : H1Density flatLine := by
    refine ⟨hlip.lipschitzOnWith.absolutelyContinuousOnInterval,?_,
      fun x _ => by unfold flatLine; positivity,?_⟩
    · refine (intervalIntegrable_const (c := (4:ℝ))).mono_fun
        ((measurable_deriv _).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      change ‖deriv flatLine x ^ 2‖ ≤ ‖(4:ℝ)‖
      rw [norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      nlinarith [hd x,abs_nonneg (deriv flatLine x)]
    · have hi (a b : ℝ) : IntervalIntegrable flatLine volume a b := flatLine_cont.intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1)]
      have e1 : ∫ x in (0:ℝ)..1/2, flatLine x = ∫ x in (0:ℝ)..1/2, (3/4:ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by norm_num)] at hx
        simp only [flatLine]
        rw [max_eq_left (by linarith [hx.2]),add_zero]
      have e2 : ∫ x in (1/2:ℝ)..1, flatLine x = ∫ x in (1/2:ℝ)..1, (2*x-1/4) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by norm_num)] at hx
        simp only [flatLine]
        rw [max_eq_right (by linarith [hx.1])]
        ring
      rw [e1,e2,intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
        intervalIntegral.integral_const_mul,integral_id]
      norm_num
  have hlo (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 3/4 ≤ ext flatLine x := by
    rw [ext_eq hx,flatLine]; linarith [le_max_left 0 (2*x-1)]
  have hhi (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ext flatLine x ≤ 7/4 := by
    rw [ext_eq hx,flatLine]
    linarith [max_le (show (0:ℝ) ≤ 1 by norm_num) (show 2*x-1 ≤ 1 by linarith [hx.2])]
  have sub {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1) : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  refine ⟨hf,⟨?_,?_,?_,?_⟩,by simp,by norm_num,hlo,hhi,?_,?_⟩
  · intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> norm_num
  · intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> norm_num
  · intro e he d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at he hd
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> simp
  · intro x hx
    rcases lt_or_ge x (1/2) with h | h
    · exact ⟨(0,1/2),by simp,hx.1,h⟩
    · exact ⟨(1/2,1),by simp,h,hx.2⟩
  · intro e he
    obtain rfl := Finset.mem_singleton.mp he
    refine ⟨fun _ => 2,2,2,2,1,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num,le_rfl,?_,hf.dens.cont,continuousOn_const,?_,fun x hx => hlo x (sub hx),
      fun x hx => hhi x (sub hx),by norm_num,by simp,by simp,le_rfl,?_⟩
    · intro x hx y hy
      rw [ext_eq (sub hx),ext_eq (sub hy)]
      exact flatLine_lip x y
    · intro x hx
      exact flatLine_right hx.1
    · intro x _ y _
      simp
  · intro e he hs x hx y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at he hs
    rcases he with rfl | rfl
    · have h (z : ℝ) (hz : z ∈ Icc (0:ℝ) (1/2)) : ext flatLine z = 3/4 := by
        rw [ext_eq ⟨hz.1,by linarith [hz.2]⟩,flatLine,max_eq_left (by linarith [hz.2]),add_zero]
      rw [h x hx,h y hy]
    · exact absurd rfl hs

/-- **No hypotheses left.** The density is flat on [0,1/2], w = n^{-1/2} and the loss is squared
error, with the explicit prices (1 ± √e)L of `sqrtMargin`. The constant is positive, so the two
risks differ. -/
theorem flat_jump :
    let w : ℕ → ℝ := fun n => (n:ℝ)^(-(1/2:ℝ))
    0 < fastConst flatLine 1 ∧
    Tendsto (scaledRisk flatLine 1 1 w fun n => (1+sqrtMargin w n)*gap w n) atTop
      (𝓝 (fastConst flatLine 1)) ∧
    Tendsto (scaledRisk flatLine 1 1 w fun n => (1-sqrtMargin w n)*gap w n) atTop
      (𝓝 (3*fastConst flatLine 1)) := by
  intro w
  obtain ⟨hf,P⟩ := flatLine_pieces
  have hS : ({(1/2,1)} : Bins).Nonempty := Finset.singleton_nonempty _
  have hj := price_jump_pieces (α := 1) (γ := 1) hf P hS zero_le_one zero_le_one dense_half
    dense_half.sqrt_margin
  refine ⟨?_,hj.1,hj.2.1⟩
  rw [← allocation_slope]
  have e := AttainedModel.allocation_eq hf P (γ := 1) zero_le_one
  change allocation (ext flatLine) (slope flatLine) 1 = _ at e
  rw [e]
  exact half_pos (LocatePrice.positive P hS 1)

end OracleCount.Penalised.Extreme.Fast
