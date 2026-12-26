module

public import TwoNormal.PinMAvg
public import TwoNormal.PinBFourth
import Mathlib.Tactic

/-!
# Bounds and limits for the moments of the number of crossings

`mom_bound`: the first two moments of the number of crossings of any line by `k` uniform
observations. `mom_limit`: their limits, in units of `√m` for `k` near `m/2`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw)
open TameBins.FlatPiece (uniformLaw ups line ups_le)

theorem integrable_ups (r k : ℕ) (d : ℝ) :
    Integrable (fun Y => (ups (line 0 d) Y (Ioc 0 1) : ℝ) ^ r) (iidLaw uniformLaw k) :=
  integrable_count (measurable_line_ups _ _ _ measurableSet_Ioc) (ups_le _ · _) r

/-- A moment in terms of the moment of twice its order, in any unit. -/
theorem mom_step (r k : ℕ) (d : ℝ) {s : ℝ} (hs : 0 < s) :
    mom r k d ≤ (mom (2 * r) k d / s + s) / 2 := by
  have e : (mom (2 * r) k d / s + s) / 2 = ∫ Y, ((ups (line 0 d) Y (Ioc 0 1) : ℝ) ^ (2 * r) / s
      + s) / 2 ∂iidLaw uniformLaw k := by
    rw [integral_div, integral_add ((integrable_ups _ _ _).div_const _) (integrable_const _),
      integral_div]
    simp [mom]
  rw [e]
  refine integral_mono (integrable_ups _ _ _) ((((integrable_ups _ _ _).div_const _).add
    (integrable_const _)).div_const _) fun Y => ?_
  simp only
  set x : ℝ := (ups (line 0 d) Y (Ioc 0 1) : ℝ) ^ r
  have : (ups (line 0 d) Y (Ioc 0 1) : ℝ) ^ (2 * r) = x ^ 2 := by rw [← pow_mul, mul_comm]
  rw [this, le_div_iff₀ two_pos, div_add' _ _ _ hs.ne', le_div_iff₀ hs]
  nlinarith [sq_nonneg (x - s)]

/-- **Bounds for all lines.** -/
theorem mom_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (d : ℝ), mom 1 k d ≤ C * (√k + |d - k|) ∧
    mom 2 k d ≤ C * (k + (d - k) ^ 2) := by
  obtain ⟨C, hC, H⟩ := mom_fourth
  refine ⟨C + 1, by linarith, fun k d => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mom_zero one_ne_zero, mom_zero two_ne_zero]
    constructor <;> positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := Real.sqrt_pos.2 hk0
  have hs2 : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have h2 : mom 2 k d ≤ (C + 1) / 2 * (k + (d - k) ^ 2) := by
    refine (mom_step 2 k d (s := k + (d - k) ^ 2) (by positivity)).trans ?_
    have : mom (2 * 2) k d / (k + (d - k) ^ 2) ≤ C * (k + (d - k) ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      refine (H k d).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      nlinarith [mul_nonneg hk0.le (sq_nonneg (d - k))]
    linarith
  have h1 : mom 1 k d ≤ (C + 3) / 4 * (√k + |d - k|) := by
    refine (mom_step 1 k d (s := √k + |d - k|) (by positivity)).trans ?_
    have : mom (2 * 1) k d / (√k + |d - k|) ≤ (C + 1) / 2 * (√k + |d - k|) := by
      rw [div_le_iff₀ (by positivity), mul_assoc]
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      rw [← sq_abs (d - k)]; nth_rw 1 [← hs2]
      nlinarith [mul_nonneg hs.le (abs_nonneg (d - k))]
    linarith
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **Limits** for `a` observations and a line to `d`, with `a - d` of the order `√m`. -/
theorem mom_limit {m a : ℕ → ℕ} {d : ℕ → ℝ} {t : ℝ} (hm : Tendsto m atTop atTop)
    (ha : Tendsto (fun i => (a i : ℝ) / m i) atTop (𝓝 (1 / 2)))
    (hd : Tendsto (fun i => ((a i : ℝ) - d i) / √(m i)) atTop (𝓝 t)) :
    Tendsto (fun i => mom 1 (a i) (d i) / √(m i)) atTop (𝓝 (halfMean |t|)) ∧
      Tendsto (fun i => mom 2 (a i) (d i) / m i) atTop (𝓝 (halfSecond |t|)) := by
  have hm0 : ∀ᶠ i in atTop, (0 : ℝ) < m i :=
    (hm.eventually_gt_atTop 0).mono fun i h => by exact_mod_cast h
  have hmr : Tendsto (fun i => (m i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have har : Tendsto (fun i => (a i : ℝ)) atTop atTop := by
    refine (ha.pos_mul_atTop (by norm_num) hmr).congr' ?_
    filter_upwards [hm0] with i h
    field_simp
  have hat : Tendsto a atTop atTop := tendsto_natCast_atTop_iff.1 har
  have ha0 : ∀ᶠ i in atTop, (0 : ℝ) < a i := har.eventually_gt_atTop 0
  have hq : Tendsto (fun i => √(a i) / √(m i)) atTop (𝓝 √(1 / 2)) := by
    simpa only [Real.sqrt_div (Nat.cast_nonneg _)] using ha.sqrt
  have h2 : 0 < √(1 / 2 : ℝ) := by positivity
  have h3 : √2 * √(1 / 2 : ℝ) = 1 := by
    rw [← Real.sqrt_mul zero_le_two]; norm_num
  have hD : Tendsto (fun i => (d i - a i) / √(a i)) atTop (𝓝 (-t / √(1 / 2))) := by
    refine (hd.neg.div hq h2.ne').congr' ?_
    filter_upwards [hm0, ha0] with i g1 g2
    have := Real.sqrt_pos.2 g1
    have := Real.sqrt_pos.2 g2
    change -(((a i : ℝ) - d i) / √(m i)) / (√(a i) / √(m i)) = _
    field_simp; ring
  obtain ⟨l1, l2⟩ := ups_limit hat hD
  have e : |-t / √(1 / 2)| / √2 = |t| := by
    rw [abs_div, abs_neg, abs_of_pos h2, div_div, mul_comm, h3, div_one]
  rw [e] at l1 l2
  constructor
  · have := l1.mul hq
    rw [mul_right_comm, h3, one_mul] at this
    refine this.congr' ?_
    filter_upwards [hm0, ha0] with i g1 g2
    have := Real.sqrt_pos.2 g2
    simp only [mom, pow_one]; field_simp
  · have := l2.mul ha
    rw [show 2 * halfSecond |t| * (1 / 2) = halfSecond |t| by ring] at this
    refine this.congr' ?_
    filter_upwards [hm0, ha0] with i g1 g2
    simp only [mom]; field_simp

end TwoNormal
