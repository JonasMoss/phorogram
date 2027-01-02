module

public import FrequencyRule.Compare
public import FrequencyRule.Low

/-! # The search for the best histogram uses the density through its slope

`gapF X B` is the empirical distribution function minus the integral of the histogram.
`histLoss_slope`: the loss is ∫ h² - 2 ∫ gapF · f' plus a term that does not depend on the
histogram. `slope_compare`: the loss of a minimizer with another slope s in place of f'.
`slope_steep`, `slope_flat`: with the slope σ f' the loss is monotone in σ on each side of 1. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f s : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {D : ℝ → ℝ} {w τ : ℝ}

/-- **The criterion** with the slope s. -/
def slopeCrit {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) (B : Bins) : ℝ :=
  (∫ x in (0:ℝ)..1, histogram X B x ^ 2) - 2 * ∫ x in (0:ℝ)..1, gapF X B x * s x

/-- B minimizes the criterion up to τ over the partitions with bins of length at most w. -/
def SlopeFit {n : ℕ} (X : Fin n → ℝ) (w : ℝ) (s : ℝ → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  Short w B ∧ ∀ C, Short w C → slopeCrit X s B ≤ slopeCrit X s C + τ

private theorem jump_deriv (h : AbsolutelyContinuousOnInterval f 0 1) {y : ℝ}
    (hy : y ∈ Ico (0:ℝ) 1) :
    IntervalIntegrable (fun t => (if y < t then (1:ℝ) else 0) * deriv f t) volume 0 1 ∧
      ∫ t in (0:ℝ)..1, (if y < t then (1:ℝ) else 0) * deriv f t = f 1 - f y := by
  have hi := h.intervalIntegrable_deriv
  have e : (fun t => (if y < t then (1:ℝ) else 0) * deriv f t) = (Ioi y).indicator (deriv f) := by
    funext t; by_cases ht : y < t <;> simp [indicator, ht]
  rw [e]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    exact hi.indicator measurableSet_Ioi
  · rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioi,
      Ioc_inter_Ioi, sup_eq_right.mpr hy.1, ← intervalIntegral.integral_of_le hy.2.le]
    refine (h.mono ?_).integral_deriv_eq_sub
    rw [uIcc_of_le hy.2.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hy.1 le_rfl

/-- By parts, for an absolutely continuous function. -/
theorem gap_parts_ac (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B)
    (h : AbsolutelyContinuousOnInterval f 0 1) :
    (∫ x in (0:ℝ)..1, histogram X B x * f x) - (∑ i, f (X i)) / n =
      ∫ x in (0:ℝ)..1, gapF X B x * deriv f x := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hh := hB.histogram_integrable X
  have hac := hh.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have h1 := hac.integral_mul_deriv_eq_deriv_mul h
  rw [histogram_one hn hX hB, intervalIntegral.integral_same, one_mul, zero_mul, sub_zero] at h1
  have h2 : ∫ x in (0:ℝ)..1, deriv (fun y => ∫ t in (0:ℝ)..y, histogram X B t) x * f x =
      ∫ x in (0:ℝ)..1, histogram X B x * f x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hh.ae_hasDerivAt_integral] with x hx hx'
    rw [(hx (uIoc_subset_uIcc hx') 0 (by simp)).deriv]
  rw [h2] at h1
  have e (x : ℝ) : leftCDF X x * deriv f x =
      (∑ i, (if X i < x then (1:ℝ) else 0) * deriv f x) / n := by
    rw [leftCDF, div_mul_eq_mul_div, Finset.sum_mul]
  have h3 : ∫ x in (0:ℝ)..1, leftCDF X x * deriv f x = f 1 - (∑ i, f (X i)) / n := by
    simp_rw [e]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum fun i _ => (jump_deriv h (hX i)).1]
    simp_rw [fun i => (jump_deriv h (hX i)).2]
    rw [Finset.sum_sub_distrib, sub_div]
    simp [hn0]
  have h4 : IntervalIntegrable (fun x => leftCDF X x * deriv f x) volume 0 1 := by
    simp_rw [e]
    have := (IntervalIntegrable.sum Finset.univ fun i _ => (jump_deriv h (hX i)).1).div_const (n:ℝ)
    simpa only [Finset.sum_apply] using this
  have h5 : IntervalIntegrable (fun x => (∫ t in (0:ℝ)..x, histogram X B t) * deriv f x)
      volume 0 1 := h.intervalIntegrable_deriv.continuousOn_mul hac.continuousOn
  have h6 : ∫ x in (0:ℝ)..1, gapF X B x * deriv f x =
      (∫ x in (0:ℝ)..1, leftCDF X x * deriv f x) -
        ∫ x in (0:ℝ)..1, (∫ t in (0:ℝ)..x, histogram X B t) * deriv f x := by
    rw [← intervalIntegral.integral_sub h4 h5]
    exact intervalIntegral.integral_congr fun x _ => sub_mul _ _ _
  rw [h6, h1, h3]; ring

/-- The part of the loss that does not depend on the histogram. -/
def lossConst {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, f x ^ 2) - 2 * ((∑ i, f (X i)) / n)

/-- The identity for any absolutely continuous target. -/
theorem histLoss_slope_ac (h : AbsolutelyContinuousOnInterval f 0 1) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) :
    histLoss f X B = slopeCrit X (deriv f) B + lossConst f X := by
  have hc : ContinuousOn f (uIcc 0 1) := h.continuousOn
  have i1 := memLp_sq_int (histogram_memLp X B)
  have i2 : IntervalIntegrable (fun x => histogram X B x * f x) volume 0 1 :=
    (hB.histogram_integrable X).mul_continuousOn hc
  have i3 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 := (hc.pow 2).intervalIntegrable
  have e : histLoss f X B = (∫ x in (0:ℝ)..1, histogram X B x ^ 2) -
      2 * (∫ x in (0:ℝ)..1, histogram X B x * f x) + ∫ x in (0:ℝ)..1, f x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 (i2.const_mul 2),
      ← intervalIntegral.integral_add (i1.sub (i2.const_mul 2)) i3]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have k := gap_parts_ac hn hX hB h
  rw [e, slopeCrit, lossConst, ← k]; ring

/-- **The identity.** Up to a constant the loss is the criterion with the slope of f. -/
theorem histLoss_slope (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hB : FreePartition B) : histLoss f X B = slopeCrit X (deriv f) B + lossConst f X :=
  histLoss_slope_ac h.ac hn hX hB

/-- The price of a wrong slope. -/
theorem crit_sub (h : H1Density f) (hs : MemLp s 2 unitVol) (hB : FreePartition B) :
    |slopeCrit X s B - slopeCrit X (deriv f) B| ≤
      2 * (√(∫ x in (0:ℝ)..1, gapF X B x ^ 2) * √(sqDist s (deriv f))) := by
  have hg := gap_memLp hB X
  have hd := deriv_memLp h
  have e : slopeCrit X s B - slopeCrit X (deriv f) B =
      -2 * ∫ x in (0:ℝ)..1, gapF X B x * (s x - deriv f x) := by
    have : ∫ x in (0:ℝ)..1, gapF X B x * (s x - deriv f x) =
        (∫ x in (0:ℝ)..1, gapF X B x * s x) - ∫ x in (0:ℝ)..1, gapF X B x * deriv f x := by
      rw [← intervalIntegral.integral_sub (mul_int hg hs) (mul_int hg hd)]
      exact intervalIntegral.integral_congr fun x _ => mul_sub _ _ _
    rw [this, slopeCrit, slopeCrit]; ring
  rw [e, abs_mul, abs_neg, abs_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  simp_rw [abs_mul]
  exact unit_cauchy hg (hs.sub hd)

/-- **Comparison on one sample.** -/
theorem slope_compare (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hs : MemLp s 2 unitVol) (hD : ErrBound f X w D) (hD2 : MemLp D 2 unitVol) (hw : 0 ≤ w)
    (hB : SlopeFit X w s τ B) (hC : Short w C) :
    histLoss f X B ≤ histLoss f X C + τ +
      4 * (√(8 * (∫ x in (0:ℝ)..1, D x ^ 2) + 8 * w ^ 4 * ∫ x in (0:ℝ)..1, deriv f x ^ 2) *
        √(sqDist s (deriv f))) := by
  have key {A : Bins} (hA : Short w A) := (crit_sub (X := X) h hs hA.1).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (gap_sq h hX hA hD hD2 hw)) (Real.sqrt_nonneg _)) zero_le_two)
  have k1 := abs_le.mp (key hB.1)
  have k2 := abs_le.mp (key hC)
  rw [histLoss_slope h hn hX hB.1.1, histLoss_slope h hn hX hC.1]
  linarith [hB.2 C hC, k1.1, k2.2]

/-! ### Slopes that are too steep or too flat -/

theorem slopeCrit_mul (X : Fin n → ℝ) (s : ℝ → ℝ) (σ : ℝ) (B : Bins) :
    slopeCrit X (fun x => σ * s x) B =
      slopeCrit X s B - 2 * (σ - 1) * ∫ x in (0:ℝ)..1, gapF X B x * s x := by
  have : ∫ x in (0:ℝ)..1, gapF X B x * (σ * s x) = σ * ∫ x in (0:ℝ)..1, gapF X B x * s x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [slopeCrit, slopeCrit, this]; ring

/-- **Too steep.** For 1 ≤ σ ≤ ρ a minimizer with the slope σ f' has at most the loss of a minimizer
with the slope ρ f', on every sample and for every menu of partitions. -/
theorem slope_steep (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    {M : Set Bins} (hM : ∀ B ∈ M, FreePartition B) {σ ρ : ℝ} (hσ : 1 ≤ σ) (hρ : σ < ρ)
    (hB : B ∈ M) (hC : C ∈ M)
    (hB' : slopeCrit X (fun x => σ * deriv f x) B ≤ slopeCrit X (fun x => σ * deriv f x) C)
    (hC' : slopeCrit X (fun x => ρ * deriv f x) C ≤ slopeCrit X (fun x => ρ * deriv f x) B) :
    histLoss f X B ≤ histLoss f X C := by
  rw [histLoss_slope h hn hX (hM B hB), histLoss_slope h hn hX (hM C hC)]
  rw [slopeCrit_mul, slopeCrit_mul] at hB' hC'
  set a := ∫ x in (0:ℝ)..1, gapF X B x * deriv f x
  set b := ∫ x in (0:ℝ)..1, gapF X C x * deriv f x
  have h1 : a ≤ b := by
    by_contra hc
    nlinarith [mul_pos (sub_pos.mpr hρ) (sub_pos.mpr (not_le.mp hc))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr h1), mul_nonneg (sub_nonneg.mpr hσ)
    (sub_nonneg.mpr hB'), mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr hC'), hρ]

/-- **Too flat.** For ρ ≤ σ ≤ 1 the same. -/
theorem slope_flat (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    {M : Set Bins} (hM : ∀ B ∈ M, FreePartition B) {σ ρ : ℝ} (hσ : σ ≤ 1) (hρ : ρ < σ)
    (hB : B ∈ M) (hC : C ∈ M)
    (hB' : slopeCrit X (fun x => σ * deriv f x) B ≤ slopeCrit X (fun x => σ * deriv f x) C)
    (hC' : slopeCrit X (fun x => ρ * deriv f x) C ≤ slopeCrit X (fun x => ρ * deriv f x) B) :
    histLoss f X B ≤ histLoss f X C := by
  rw [histLoss_slope h hn hX (hM B hB), histLoss_slope h hn hX (hM C hC)]
  rw [slopeCrit_mul, slopeCrit_mul] at hB' hC'
  set a := ∫ x in (0:ℝ)..1, gapF X B x * deriv f x
  set b := ∫ x in (0:ℝ)..1, gapF X C x * deriv f x
  have h1 : b ≤ a := by
    by_contra hc
    nlinarith [mul_pos (sub_pos.mpr hρ) (sub_pos.mpr (not_le.mp hc))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr h1)]

end OracleCount.SlopeRule
