import Greedy.Clipped
import Greedy.TruePath

/-!
# Slope error from a uniform count bound

Integrating the empirical CDF discrepancy over the full interval
recovers the signed error of the raw method-of-moments slope. Clipping
cannot increase the absolute error for a slope in [0,2].
-/

open MeasureTheory Set OracleCount GreedyAffine GreedyLimits
noncomputable section
namespace GreedyEmpirical

private theorem step_mono (s : ℝ) :
    Monotone (fun t => if s < t then (1 : ℝ) else 0) := by
  intro a b hab
  by_cases ha : s < a
  · simp [ha, ha.trans_le hab]
  · simp [ha]; split <;> norm_num

private theorem step_integral {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, if s < t then (1 : ℝ) else 0) = 1 - s := by
  have hL : (∫ t in (0:ℝ)..s, if s < t then (1 : ℝ) else 0) = ∫ _ in (0:ℝ)..s, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hs.1.le] at ht
    exact ite_eq_right (not_lt.mpr ht.2)
  have hR : (∫ t in s..1, if s < t then (1 : ℝ) else 0) = ∫ _ in s..1, (1:ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le hs.2.le] at ht
    exact ite_eq_left ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((step_mono s).intervalIntegrable (b := s)) (step_mono s).intervalIntegrable, hL, hR]
  simp

/-- The integral of the left empirical CDF is one minus the sample mean. -/
theorem leftCDF_integral {n : ℕ} {X : Fin n → ℝ} (hn : 0 < n)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, leftCDF X t) = 1 - (∑ i, X i) / (n:ℝ) := by
  unfold leftCDF
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (f := fun i t => if X i < t then (1 : ℝ) else 0)
    (fun i _ => (step_mono (X i)).intervalIntegrable)]
  simp_rw [fun i => step_integral (hx i), Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]

private theorem affine_cdf_integral (b : ℝ) :
    (∫ t in (0:ℝ)..1, GreedyAffine.cdf b t) = 1/2 - b/12 := by
  have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hi : Continuous (fun t : ℝ => b * (t^2 - t) / 2) := by fun_prop
  unfold GreedyAffine.cdf
  rw [intervalIntegral.integral_add hid (hi.intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => t^2) by fun_prop).intervalIntegrable _ _) hid,
    integral_pow, integral_id]
  norm_num
  ring

/-- Exact signed identity before clipping. -/
theorem rawSlope_identity {b : ℝ} {n : ℕ} {X : Fin n → ℝ} (hn : 0 < n)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, (n:ℝ) * (leftCDF X t - GreedyAffine.cdf b t)) =
      (n:ℝ) * (b - rawSlope X) / 12 := by
  have hc : Continuous (GreedyAffine.cdf b) := by unfold GreedyAffine.cdf; fun_prop
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (leftCDF_mono X).intervalIntegrable
      (hc.intervalIntegrable _ _), leftCDF_integral hn hx, affine_cdf_integral, rawSlope]
  ring

/-- A full-interval count envelope controls the slope of the clipped pilot
deterministically, also for samples with ties. -/
theorem slope_bound {b R : ℝ} {n : ℕ} {X : Fin n → ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hn : 0 < n) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hc : Counts (line b) X 0 1 R) :
    scale n ^ 2 * |b - clippedSlope X| ≤ 12 * R := by
  have hz : leftCDF X 0 = 0 := by
    simp [leftCDF, fun i => not_lt.mpr (hx i).1.le]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := R * scale n) (f := fun t => (n:ℝ) * (leftCDF X t - GreedyAffine.cdf b t))
    fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      have hct := hc 0 t le_rfl ht.1.le ht.2
      rw [massErr, sampleMass_eq X ht.1.le, hz, prim_zero, sub_zero, sub_zero,
        prim_line_ext b (Ioc_subset_Icc_self ht)] at hct
      rw [Real.norm_eq_abs]
      exact le_trans (le_add_of_nonneg_right (by norm_num)) hct
  rw [rawSlope_identity hn hx, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
    (Nat.cast_nonneg n : (0:ℝ) ≤ n), sub_zero, abs_one, mul_one] at h
  rw [abs_of_pos (by norm_num : (0:ℝ) < 12)] at h
  have hclip : |b - clippedSlope X| ≤ |b - rawSlope X| := by
    rw [abs_sub_comm b, abs_sub_comm b]
    exact sq_le_sq.mp (clippedSlope_contract hb hb' X)
  apply (mul_le_mul_iff_left₀ (scale_pos hn)).mp
  calc
    _ = scale n ^ 3 * |b - clippedSlope X| := by ring
    _ ≤ (n:ℝ) * |b - rawSlope X| := by
      rw [cube]
      exact mul_le_mul_of_nonneg_left hclip (Nat.cast_nonneg _)
    _ ≤ 12 * R * scale n := by linarith

end GreedyEmpirical
