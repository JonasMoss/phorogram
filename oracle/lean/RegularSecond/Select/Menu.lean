module

public import RegularSecond.Select.Interface

/-! # Orders of magnitude on the menu -/

open MeasureTheory Set Filter Real Asymptotics
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

theorem tendsto_natCast_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

/-- Powers of n beat powers of log n. -/
theorem eventually_log_le (s : ℝ) {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log n ^ s ≤ c * (n:ℝ) ^ r := by
  have h := ((isLittleO_log_rpow_rpow_atTop s hr).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def hc
  filter_upwards [h, eventually_ge_atTop 1] with n h1 h2
  have h3 : (1:ℝ) ≤ n := by exact_mod_cast h2
  simp only [Function.comp_apply, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (rpow_nonneg (log_nonneg h3) s), abs_of_nonneg (by positivity)] at h1
  exact h1

theorem eventually_log_ge (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

/-- On the menu m is at least any power of n below 1/3. -/
theorem menu_ge {r : ℝ} (hr : r < 1 / 3) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, c * (n:ℝ) ^ r ≤ m := by
  have h0 : (0:ℝ) < 1 / (|c| + 1) := by positivity
  filter_upwards [eventually_log_le 1 (sub_pos.mpr hr) h0, eventually_log_ge 1,
    eventually_ge_atTop 1] with n h1 h2 h3 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  refine le_trans ?_ hm.1
  rw [rpow_one] at h1
  rw [le_div_iff₀ (by linarith)]
  have h4 : c ≤ |c| + 1 := (le_abs_self c).trans (by linarith)
  calc _ ≤ (|c| + 1) * (n:ℝ) ^ r * (1 / (|c| + 1) * (n:ℝ) ^ (1 / 3 - r)) := by gcongr
    _ = (n:ℝ) ^ r * (n:ℝ) ^ (1 / 3 - r) := by field_simp
    _ = _ := by rw [← rpow_add hn]; congr 1; ring

theorem menu_le : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, m ≤ n := by
  filter_upwards [eventually_log_le 1 (by norm_num : (0:ℝ) < 2 / 3) one_pos,
    eventually_ge_atTop 1] with n h1 h3 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  rw [rpow_one, one_mul] at h1
  have : (m:ℝ) ≤ n := by
    refine hm.2.trans ?_
    calc _ ≤ (n:ℝ) ^ (1 / 3 : ℝ) * (n:ℝ) ^ (2 / 3 : ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hn]; norm_num
  exact_mod_cast this

/-- $m^2\sqrt m$ is at least any power of n below 5/6. -/
theorem menu_ge_pow {r : ℝ} (hr : r < 5 / 6) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, c * (n:ℝ) ^ r ≤ m ^ 2 * √m := by
  filter_upwards [menu_ge (r := 2 / 5 * r) (by linarith) (c ^ (2 / 5 : ℝ)),
    eventually_ge_atTop 1] with n h1 h3 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  have h2 := h1 m hm
  have e : (m:ℝ) ^ 2 * √m = (m:ℝ) ^ (5 / 2 : ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    have : (0:ℝ) < m := by exact_mod_cast hm0
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_add this]; norm_num
  rw [e]
  calc _ = (c ^ (2 / 5 : ℝ) * (n:ℝ) ^ (2 / 5 * r)) ^ (5 / 2 : ℝ) := by
        rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hc.le, ← rpow_mul hn.le,
          show (2 / 5 : ℝ) * (5 / 2) = 1 by norm_num, rpow_one]
        congr 2; ring
    _ ≤ _ := rpow_le_rpow (by positivity) h2 (by norm_num)

/-- $n\,e^{-cn^r}\to0$. -/
theorem tendsto_mul_exp {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n:ℝ) * exp (-(c * (n:ℝ) ^ r))) atTop (𝓝 0) := by
  have h1 : ∀ᶠ n : ℕ in atTop, (n:ℝ) * exp (-(c * (n:ℝ) ^ r)) ≤ (n:ℝ) ^ (-1 : ℝ) := by
    filter_upwards [eventually_log_le 1 hr (show 0 < c / 2 by positivity),
      eventually_ge_atTop 1] with n h1 h3
    have hn : (0:ℝ) < n := by exact_mod_cast h3
    rw [rpow_one] at h1
    calc _ = exp (log n - c * (n:ℝ) ^ r) := by
          rw [sub_eq_add_neg, exp_add, exp_log hn]
      _ ≤ exp (log n * (-1)) := exp_le_exp.mpr (by linarith)
      _ = _ := (rpow_def_of_pos hn _).symm
  have h2 : Tendsto (fun n : ℕ => (n:ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' (.of_forall fun n => by positivity) h1 h2

/-- A probability bounded by a null sequence. -/
theorem tendsto_measure_of_le {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {P : ∀ n, Measure (α n)} {S : ∀ n, Set (α n)} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, P n (S n) ≤ ENNReal.ofReal (u n)) :
    Tendsto (fun n => P n (S n)) atTop (𝓝 0) := by
  have := ENNReal.tendsto_ofReal hu
  rw [ENNReal.ofReal_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    (.of_forall fun _ => zero_le) h

end OracleCount.RegularSecond
