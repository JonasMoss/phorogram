module

public import RegularSecond.Noise.MenuTransfer

/-! # The best number of bins: elementary facts -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

theorem energy_pos (hf : UnitDensity f f') : 0 < slopeEnergy f' := hf.nonuniform

theorem best_cube (hf : UnitDensity f f') (n : ℕ) :
    6 * bestCount f' n ^ 3 = slopeEnergy f' * n := by
  have := energy_pos hf
  rw [bestCount, ← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num
  ring

/-- m₀ is a constant times the cube root of n. -/
theorem best_eq (hf : UnitDensity f f') (n : ℕ) :
    bestCount f' n = (slopeEnergy f' / 6) ^ (1/3:ℝ) * (n:ℝ) ^ (1/3:ℝ) := by
  have := energy_pos hf
  rw [bestCount, ← mul_rpow (by positivity) (by positivity)]
  congr 1; ring

/-- Powers of log n are small against powers of m₀. -/
theorem log_le_best (hf : UnitDensity f f') (k : ℕ) (C : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, C * log n ^ k ≤ bestCount f' n ^ p := by
  have hA := energy_pos hf
  set c := (slopeEnergy f' / 6) ^ (1/3:ℝ)
  have hc : 0 < c := by positivity
  filter_upwards [log_pow_le k (C / c ^ p) (p := 1/3 * p) (by positivity)] with n h
  rw [best_eq hf, mul_rpow hc.le (by positivity), ← rpow_mul (x := (n:ℝ)) n.cast_nonneg]
  have hq := (rpow_pos_of_pos hc p).ne'
  calc _ = c ^ p * (C / c ^ p * log n ^ k) := by
        generalize c ^ p = q at hq ⊢; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (rpow_nonneg hc.le p)

theorem best_tendsto (hf : UnitDensity f f') : Tendsto (bestCount f') atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [log_le_best hf 0 B one_pos] with n h
  simpa using h

/-- log n and log m₀ are of the same order. -/
theorem log_best (hf : UnitDensity f f') : ∀ᶠ n : ℕ in atTop,
    log (n:ℝ) ≤ 4 * log (bestCount f' n) ∧ 1 ≤ log (bestCount f' n) := by
  have hA := energy_pos hf
  have hb := best_tendsto hf
  filter_upwards [hb.eventually_ge_atTop (6 / slopeEnergy f'), hb.eventually_ge_atTop (exp 1),
    eventually_ge_atTop 1] with n h1 h2 hn
  set b := bestCount f' n
  have hb0 : 0 < b := (exp_pos 1).trans_le h2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, by rwa [le_log_iff_exp_le hb0]⟩
  rw [show 4 * log b = log (b ^ 4) by rw [log_pow]; norm_num]
  refine log_le_log hn' ?_
  have h3 := best_cube hf n
  have h4 : (n:ℝ) = 6 / slopeEnergy f' * b ^ 3 := by field_simp; linarith
  rw [h4]
  calc _ ≤ b * b ^ 3 := by gcongr
    _ = _ := by ring

/-- Numbers of bins near m₀ are in the menu, and their forms have variance of order m₀/n². -/
theorem near_menu (hf : UnitDensity f f') : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    |(m:ℝ) - bestCount f' n| ≤ bestCount f' n / 2 → m ∈ menuF n := by
  have hA := energy_pos hf
  set c := (slopeEnergy f' / 6) ^ (1/3:ℝ)
  have hc : 0 < c := by positivity
  filter_upwards [menu_facts, log_ge (2 / c), log_ge (2 * c), eventually_ge_atTop 1]
    with n ⟨hL, h1⟩ h2 h3 hn m hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hmem : m ∈ menu n := by
    rw [best_eq hf] at hm
    change |(m:ℝ) - c * (n:ℝ) ^ (1/3:ℝ)| ≤ c * (n:ℝ) ^ (1/3:ℝ) / 2 at hm
    set t := (n:ℝ) ^ (1/3:ℝ)
    have ht : 0 < t := by positivity
    have hm := abs_le.mp hm
    rw [div_le_iff₀ hc] at h2
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have : t * 2 ≤ t * (log n * c) := by gcongr
      nlinarith [hm.1]
    · nlinarith [hm.2]
  exact mem_menuF.mpr ⟨h1 m hmem, hmem⟩

theorem near_size (hf : UnitDensity f f') : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    |(m:ℝ) - bestCount f' n| ≤ bestCount f' n / 2 →
      vSize n m ≤ C * (bestCount f' n / n ^ 2) := by
  have hA := energy_pos hf
  refine ⟨2 + 24 / slopeEnergy f', by positivity, ?_⟩
  filter_upwards [(best_tendsto hf).eventually_ge_atTop 1, eventually_ge_atTop 1] with n hb hn m hm
  have h3 := best_cube hf n
  set b := bestCount f' n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm := abs_le.mp hm
  have h1 : b / 2 ≤ m := by linarith [hm.1]
  have h2 : (m:ℝ) ≤ 2 * b := by linarith [hm.2]
  have h4 : 1 / ((n:ℝ) * m ^ 2) ≤ 24 / slopeEnergy f' * (b / n ^ 2) := by
    calc _ ≤ 1 / ((n:ℝ) * (b / 2) ^ 2) := by gcongr
      _ = 4 * n * b / (b ^ 3 * n ^ 2) := by field_simp; norm_num
      _ = 24 / slopeEnergy f' * (b / n ^ 2) := by
          have : (n:ℝ) = 6 * b ^ 3 / slopeEnergy f' := by field_simp; linarith
          have hb0 : b ≠ 0 := by positivity
          rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (-(4 * b * (n:ℝ) ^ 2)) * h3
  have h5 : (m:ℝ) / n ^ 2 ≤ 2 * (b / n ^ 2) := by rw [← mul_div_assoc]; gcongr
  rw [vSize]; linarith

/-- ‖f‖ -/
def l2 (f : ℝ → ℝ) : ℝ := √(∫ x in (0:ℝ)..1, f x ^ 2)

theorem l2_pos (hf : UnitDensity f f') : 0 < l2 f := by
  have i1 : IntervalIntegrable f volume 0 1 := hf.integrable.intervalIntegrable
  have i2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    hf.memLp.integrable_sq.intervalIntegrable
  have h : 0 ≤ ∫ x in (0:ℝ)..1, (f x ^ 2 - 2 * f x + 1) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x _ => ?_
    nlinarith [sq_nonneg (f x - 1)]
  rw [intervalIntegral.integral_add (i2.sub (i1.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_sub i2 (i1.const_mul 2), intervalIntegral.integral_const_mul,
    hf.mass] at h
  refine sqrt_pos.mpr ?_
  simp at h; linarith

theorem unitScale_eq (hf : UnitDensity f f') (n : ℕ) : unitScale f f' n =
    l2 f * √(log (bestCount f' n)) * √(bestCount f' n / n ^ 2) := by
  have hA := energy_pos hf
  have hb : 0 ≤ bestCount f' n := by unfold bestCount; positivity
  rw [unitScale, l2, sqrt_mul hb, sqrt_div hb, sqrt_sq n.cast_nonneg]; ring

/-- Powers of log n over n are small against γ_n. -/
theorem log_le_scale (hf : UnitDensity f f') (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log n ^ k / n ≤ ε * unitScale f f' n := by
  have hl := l2_pos hf
  filter_upwards [log_le_best hf k (1 / (ε * l2 f)) (p := 1/2) (by norm_num), log_best hf,
    eventually_ge_atTop 1] with n h ⟨_, h1⟩ hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ bestCount f' n := by have := energy_pos hf; unfold bestCount; positivity
  rw [← sqrt_eq_rpow, one_div, inv_mul_le_iff₀ (by positivity)] at h
  rw [unitScale_eq hf, sqrt_div hb, sqrt_sq hn'.le]
  have h2 : 1 ≤ √(log (bestCount f' n)) := one_le_sqrt.mpr h1
  calc _ ≤ ε * l2 f * √(bestCount f' n) / n := by gcongr
    _ = ε * (l2 f * 1 * (√(bestCount f' n) / n)) := by ring
    _ ≤ _ := by gcongr

end OracleCount.RegularSecond.Noise
