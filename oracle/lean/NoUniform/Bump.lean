module

public import NoUniform.Signs
public import H1Counts.Public
import Mathlib.Tactic

/-! # The bump and the family of densities

The bump is 6A u(1-u) on [0,1] and minus the same on [1,2]. The family consists of a linear density
with small slope and of small copies of the bump with signs. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform

/-! ### One bump -/

/-- The nearest point of [0,1]. -/
def clip (u : ℝ) : ℝ := max 0 (min u 1)

theorem clip_nonneg (u : ℝ) : 0 ≤ clip u := le_max_left _ _
theorem clip_le_one (u : ℝ) : clip u ≤ 1 := max_le zero_le_one (min_le_right _ _)
theorem clip_of_le {u : ℝ} (h : u ≤ 0) : clip u = 0 :=
  max_eq_left ((min_le_left _ _).trans h)
theorem clip_of_ge {u : ℝ} (h : 1 ≤ u) : clip u = 1 := by simp [clip, h]
theorem clip_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clip u = u := by simp [clip, h0, h1]
theorem clip_mono : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem clip_lip (u v : ℝ) : |clip u - clip v| ≤ |u - v| := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this v u (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (clip_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
  unfold clip
  rcases max_cases 0 (min u 1) with h1 | h1 <;> rcases max_cases 0 (min v 1) with h2 | h2 <;>
    rcases min_cases u 1 with h3 | h3 <;> rcases min_cases v 1 with h4 | h4 <;> linarith

@[fun_prop] theorem clip_cont : Continuous clip := by unfold clip; fun_prop

/-- The smooth step from 0 to 1. -/
def step (u : ℝ) : ℝ := 3*clip u^2 - 2*clip u^3

/-- Its derivative, 6u(1-u) on [0,1]. -/
def hat (u : ℝ) : ℝ := 6*clip u*(1 - clip u)

@[fun_prop] theorem step_cont : Continuous step := by unfold step; fun_prop
@[fun_prop] theorem hat_cont : Continuous hat := by unfold hat; fun_prop

theorem hat_nonneg (u : ℝ) : 0 ≤ hat u := by
  have := clip_nonneg u; have := clip_le_one u; unfold hat
  exact mul_nonneg (by linarith) (by linarith)

theorem hat_le (u : ℝ) : hat u ≤ 3/2 := by unfold hat; nlinarith [sq_nonneg (clip u - 1/2)]

theorem hat_lip (u v : ℝ) : |hat u - hat v| ≤ 6*|u - v| := by
  have e : hat u - hat v = 6*((clip u - clip v)*(1 - clip u - clip v)) := by unfold hat; ring
  rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : |1 - clip u - clip v| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [clip_nonneg u, clip_nonneg v, clip_le_one u, clip_le_one v]
  calc _ ≤ |clip u - clip v| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact clip_lip u v

theorem step_mono : Monotone step := by
  intro u v h
  have h1 := clip_mono h
  have a := clip_nonneg u
  have b := clip_le_one v
  unfold step
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg a (sub_nonneg.mpr b)),
    mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (a.trans h1) (sub_nonneg.mpr b)),
    mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg a (sub_nonneg.mpr (h1.trans b))),
    mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr b)),
    mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (a.trans h1) (sub_nonneg.mpr (h1.trans b)))]

theorem step_nonneg (u : ℝ) : 0 ≤ step u := by
  unfold step; nlinarith [clip_nonneg u, clip_le_one u, sq_nonneg (clip u)]

theorem step_le_one (u : ℝ) : step u ≤ 1 := by
  unfold step
  nlinarith [clip_nonneg u, clip_le_one u, mul_nonneg (sq_nonneg (1 - clip u)) (clip_nonneg u)]

theorem step_deriv (u : ℝ) : HasDerivAt step (hat u) u := by
  have hp (v : ℝ) : HasDerivAt (fun u : ℝ => 3*u^2 - 2*u^3) (6*v*(1-v)) v := by
    refine ((((hasDerivAt_id v).pow 2).const_mul 3).sub
      (((hasDerivAt_id v).pow 3).const_mul 2)).congr_deriv ?_
    simp; ring
  have h0 {v : ℝ} (hv : v ≤ 0) : HasDerivWithinAt step (hat v) (Iic 0) v := by
    have : hat v = 0 := by simp [hat, clip_of_le hv]
    rw [this]
    exact (hasDerivWithinAt_const v (Iic 0) (0:ℝ)).congr
      (fun w hw => by simp [step, clip_of_le hw]) (by simp [step, clip_of_le hv])
  have h1 {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : HasDerivWithinAt step (hat v) (Icc 0 1) v := by
    have : hat v = 6*v*(1-v) := by simp [hat, clip_of_mem hv.1 hv.2]
    rw [this]
    exact (hp v).hasDerivWithinAt.congr (fun w hw => by simp [step, clip_of_mem hw.1 hw.2])
      (by simp [step, clip_of_mem hv.1 hv.2])
  have h2 {v : ℝ} (hv : 1 ≤ v) : HasDerivWithinAt step (hat v) (Ici 1) v := by
    have : hat v = 0 := by simp [hat, clip_of_ge hv]
    rw [this]
    exact (hasDerivWithinAt_const v (Ici 1) (1:ℝ)).congr
      (fun w hw => by simp [step, clip_of_ge hw]; norm_num)
      (by simp [step, clip_of_ge hv]; norm_num)
  rcases lt_trichotomy u 0 with h | rfl | h
  · exact (h0 h.le).hasDerivAt (Iic_mem_nhds h)
  · refine ((h0 le_rfl).union (h1 ⟨le_rfl, zero_le_one⟩)).hasDerivAt ?_
    rw [Iic_union_Icc_eq_Iic zero_le_one]; exact Iic_mem_nhds one_pos
  rcases lt_trichotomy u 1 with h' | rfl | h'
  · exact (h1 ⟨h.le, h'.le⟩).hasDerivAt (Icc_mem_nhds h h')
  · refine ((h1 ⟨zero_le_one, le_rfl⟩).union (h2 le_rfl)).hasDerivAt ?_
    rw [Icc_union_Ici_eq_Ici zero_le_one]; exact Ici_mem_nhds one_pos
  · exact (h2 h'.le).hasDerivAt (Ici_mem_nhds h')

/-- The bump of unit height parameter. -/
def bump (u : ℝ) : ℝ := hat u - hat (u-1)

/-- The primitive of the bump. -/
def rise (u : ℝ) : ℝ := step u - step (u-1)

@[fun_prop] theorem bump_cont : Continuous bump := by unfold bump; fun_prop
@[fun_prop] theorem rise_cont : Continuous rise := by unfold rise; fun_prop

theorem bump_of_le {u : ℝ} (h : u ≤ 0) : bump u = 0 := by
  simp [bump, hat, clip_of_le h, clip_of_le (show u-1 ≤ 0 by linarith)]
theorem bump_of_ge {u : ℝ} (h : 2 ≤ u) : bump u = 0 := by
  simp [bump, hat, clip_of_ge (show 1 ≤ u by linarith), clip_of_ge (show 1 ≤ u-1 by linarith)]
theorem bump_left {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : bump u = 6*u*(1-u) := by
  simp [bump, hat, clip_of_mem h0 h1, clip_of_le (show u-1 ≤ 0 by linarith)]
theorem bump_right {u : ℝ} (h0 : 1 ≤ u) (h1 : u ≤ 2) : bump u = -(6*(u-1)*(2-u)) := by
  simp only [bump, hat, clip_of_ge h0,
    clip_of_mem (show 0 ≤ u-1 by linarith) (show u-1 ≤ 1 by linarith)]; ring

theorem rise_of_le {u : ℝ} (h : u ≤ 0) : rise u = 0 := by
  simp [rise, step, clip_of_le h, clip_of_le (show u-1 ≤ 0 by linarith)]
theorem rise_of_ge {u : ℝ} (h : 2 ≤ u) : rise u = 0 := by
  simp [rise, step, clip_of_ge (show 1 ≤ u by linarith), clip_of_ge (show 1 ≤ u-1 by linarith)]
theorem rise_nonneg (u : ℝ) : 0 ≤ rise u := sub_nonneg.mpr (step_mono (by linarith))
theorem rise_le (u : ℝ) : rise u ≤ 1 := by
  unfold rise; linarith [step_le_one u, step_nonneg (u-1)]

theorem bump_abs (u : ℝ) : |bump u| ≤ 3/2 := by
  rw [abs_le]; unfold bump
  constructor <;> linarith [hat_nonneg u, hat_nonneg (u-1), hat_le u, hat_le (u-1)]

theorem bump_lip (u v : ℝ) : |bump u - bump v| ≤ 12*|u - v| := by
  have e : bump u - bump v = (hat u - hat v) - (hat (u-1) - hat (v-1)) := by unfold bump; ring
  have h := hat_lip (u-1) (v-1)
  rw [sub_sub_sub_cancel_right] at h
  rw [e]
  linarith [abs_sub (hat u - hat v) (hat (u-1) - hat (v-1)), hat_lip u v]

theorem rise_deriv (u : ℝ) : HasDerivAt rise (bump u) u := by
  refine (step_deriv u).sub ?_
  exact ((step_deriv (u-1)).comp u ((hasDerivAt_id u).sub_const 1)).congr_deriv
    (mul_one _)

/-! ### The norms -/

theorem int_poly (a b c d e : ℝ) :
    ∫ u in (0:ℝ)..1, (a*u^4 + b*u^3 + c*u^2 + d*u + e) = a/5 + b/4 + c/3 + d/2 + e := by
  have h (u : ℝ) : HasDerivAt (fun u : ℝ => a/5*u^5 + b/4*u^4 + c/3*u^3 + d/2*u^2 + e*u)
      (a*u^4 + b*u^3 + c*u^2 + d*u + e) u := by
    refine (((((((hasDerivAt_id u).pow 5).const_mul (a/5)).add
      (((hasDerivAt_id u).pow 4).const_mul (b/4))).add
      (((hasDerivAt_id u).pow 3).const_mul (c/3))).add
      (((hasDerivAt_id u).pow 2).const_mul (d/2))).add
      ((hasDerivAt_id u).const_mul e)).congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem int_bump_sq : ∫ u in (0:ℝ)..2, bump u^2 = 12/5 := by
  have hi (p q : ℝ) : IntervalIntegrable (fun u => bump u^2) volume p q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hi _ _) (hi _ _)]
  have e1 : ∫ u in (0:ℝ)..1, bump u^2 = 6/5 := by
    rw [intervalIntegral.integral_congr
      (g := fun u => 36*u^4 + (-72)*u^3 + 36*u^2 + 0*u + 0) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu; simp only [bump_left hu.1 hu.2]; ring]
    rw [int_poly]; norm_num
  have e2 : ∫ u in (1:ℝ)..2, bump u^2 = 6/5 := by
    have : ∫ u in (0:ℝ)..1, bump (u+1)^2 = ∫ u in (1:ℝ)..2, bump u^2 := by
      rw [intervalIntegral.integral_comp_add_right (fun u => bump u^2)]; norm_num
    rw [← this, ← e1]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [bump_left hu.1 hu.2, bump_right (show 1 ≤ u+1 by linarith [hu.1])
      (show u+1 ≤ 2 by linarith [hu.2])]; ring
  rw [e1, e2]; norm_num

/-- On its left half the bump is close to a constant. -/
theorem int_left {a : ℝ} (h0 : -(1/4) ≤ a) (h1 : a ≤ 0) :
    ∫ u in a..1, (bump u - 4/5)^2 ≤ 2/5 := by
  have hi (p q : ℝ) : IntervalIntegrable (fun u => (bump u - 4/5)^2) volume p q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hi _ _) (hi _ _)]
  have e1 : ∫ u in a..0, (bump u - 4/5)^2 = -a*(16/25) := by
    rw [intervalIntegral.integral_congr (g := fun _ => (16/25:ℝ)) fun u hu => by
      rw [uIcc_of_le h1] at hu; simp only [bump_of_le hu.2]; norm_num]
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have e2 : ∫ u in (0:ℝ)..1, (bump u - 4/5)^2 = 6/25 := by
    rw [intervalIntegral.integral_congr (g := fun u => 36*u^4 + (-72)*u^3 + (228/5)*u^2 +
        (-(48/5))*u + 16/25) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu; simp only [bump_left hu.1 hu.2]; ring]
    rw [int_poly]; norm_num
  rw [e1, e2]; linarith

/-- The same on the right half. -/
theorem int_right {b : ℝ} (h0 : 2 ≤ b) (h1 : b ≤ 9/4) :
    ∫ u in (1:ℝ)..b, (bump u + 4/5)^2 ≤ 2/5 := by
  have e (u : ℝ) : bump (2-u) = -bump u := by
    have h (v : ℝ) : hat (1-v) = hat v := by
      have : clip (1-v) = 1 - clip v := by
        rcases le_total v 0 with h | h
        · rw [clip_of_le h, clip_of_ge (by linarith)]; norm_num
        rcases le_total v 1 with h' | h'
        · rw [clip_of_mem h h', clip_of_mem (by linarith) (by linarith)]
        · rw [clip_of_ge h', clip_of_le (by linarith)]; norm_num
      unfold hat; rw [this]; ring
    unfold bump
    rw [show 2-u-1 = 1-u by ring, h, show 2-u = 1-(u-1) by ring, h]; ring
  have h2 := int_left (a := 2-b) (by linarith) (by linarith)
  have h3 : ∫ u in (1:ℝ)..b, (bump (2-u) - 4/5)^2 = ∫ u in (2-b)..1, (bump u - 4/5)^2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => (bump u - 4/5)^2)]; norm_num
  rw [← h3] at h2
  refine le_trans (le_of_eq (intervalIntegral.integral_congr fun u _ => ?_)) h2
  simp only [e]; ring

/-- Change to local units. -/
theorem int_scale (G : ℝ → ℝ) {l : ℝ} (hl : 0 < l) (x a b : ℝ) :
    ∫ t in (x+a*l)..(x+b*l), G ((t-x)/l) = l * ∫ u in a..b, G u := by
  have h := intervalIntegral.smul_integral_comp_add_mul (fun t => G ((t-x)/l)) l x (a := a) (b := b)
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hl.ne', smul_eq_mul] at h
  rw [h, mul_comm a, mul_comm b]

end OracleCount.NoUniform
