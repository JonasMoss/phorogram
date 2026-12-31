import StringBins.Price
import StringBins.ThetaInt
import TautString.Constant
import TautRange.Digits
import SmallClaims.Curve
import Budget.LimitBudget
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The best partition with as many bins as the taut string

`curve_le`: with 1.327 or more bins per natural length the least loss per natural length is at most
0.5436. This is less than 0.82 G, where G is the constant of the taut string. `best_partition` is the
statement for samples. -/

open MeasureTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.StringBins
open GeneralPilot SharpRisk EdgePlaces Budget TautString AlmostSure BrownianRange

variable {f : ℝ → ℝ} {l r : ℝ}

private def mass : ℝ := ∑ k ∈ Finset.range 12, ac k

private def coef (k : ℕ) : ℝ := if k < 12 then ac k else if k = 12 then π/2 - mass else 0

private theorem coef_nonneg (k : ℕ) : 0 ≤ coef k := by
  unfold coef; split_ifs
  · exact (ac_pos k).le
  · have := cut_one 12
    simp only [BrownianRange.cut, one_pow, mul_one] at this
    exact sub_nonneg.2 this
  · exact le_rfl

private theorem coef_arc (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    arcsin x ≤ ∑ k ∈ Finset.range 13, coef k * x^(2*k+1) := by
  refine (arcsin_le 12 h0 h1).trans (le_of_eq ?_)
  have e : BrownianRange.cut 12 x = ∑ k ∈ Finset.range 12, coef k * x^(2*k+1) :=
    Finset.sum_congr rfl fun k hk => by simp only [coef, Finset.mem_range.1 hk, ite_true]
  rw [Finset.sum_range_succ (fun k => coef k * x^(2*k+1)) 12, e,
    show coef 12 = π/2 - mass by simp [coef]]
  rfl

private theorem mass_gt : 1.4 < mass := by
  unfold mass
  norm_num [Finset.sum_range_succ, ac, cof]

private theorem third_lt : ∑ k ∈ Finset.range 12, ac k/(2*k+1)^3 < 1.00699 := by
  norm_num [Finset.sum_range_succ, ac, cof]

theorem price_number {s : ℝ} (hs : 0 ≤ s) : priceP s ≤ 0.5436 + 1.327*s := by
  have h := price_le (b := 1.063) (L := 2/1.327) (by norm_num) (by norm_num) hs coef_nonneg coef_arc
  rw [Finset.sum_range_succ] at h
  have e : ∑ k ∈ Finset.range 12, coef k/(2*(k:ℝ)+1)^3 = ∑ k ∈ Finset.range 12, ac k/(2*k+1)^3 :=
    Finset.sum_congr rfl fun k hk => by simp only [coef, Finset.mem_range.1 hk, ite_true]
  rw [e, show coef 12 = π/2 - mass by simp [coef]] at h
  have h1 := mass_gt
  have h2 := third_lt
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have h3 : ∑ k ∈ Finset.range 12, ac k/(2*(k:ℝ)+1)^3 + (π/2 - mass)/(2*((12:ℕ):ℝ)+1)^3 <
      1.007004 := by
    push_cast; norm_num at *; linarith
  have h4 : (∑ k ∈ Finset.range 12, ac k/(2*(k:ℝ)+1)^3 + (π/2 - mass)/(2*((12:ℕ):ℝ)+1)^3) /
      (2*π*1.063^3*(2/1.327)) ≤ 0.08854 := by
    rw [div_le_iff₀ (by positivity)]
    norm_num at *; linarith
  refine h.trans ?_
  norm_num at *; linarith

/-- **The curve at 1.327 bins per natural length.** -/
theorem curve_le (hr : 1.327 ≤ r) : freeE r ≤ ENNReal.ofReal 0.5436 :=
  SmallClaims.freeE_le fun s hs => by
    have := price_number hs
    have := mul_le_mul_of_nonneg_right hr hs
    linarith

/-- The constant for a fixed density. -/
theorem budget_le (h : H1Density f) (hp : PiecewiseMonotone f)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 1.327 * ∫ x in (0:ℝ)..1, theta f x ≤ l) :
    budgetG f l ≤ 0.5436 * TautString.roughness f := by
  have hΘ := theta_int_pos h hp hne
  have hl0 : 0 < l := by linarith
  have h1 := share_equal h hl0 hΘ (theta_integrable h hp) (unit_integral _).symm
  have h2 := curve_le ((le_div_iff₀ hΘ).2 hl)
  have h3 := h1.trans (mul_le_mul_left h2 _)
  rw [← ENNReal.ofReal_mul (by norm_num)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (roughness_nonneg h))).1 h3

/-- **The best partition with few bins.** Let f be a nonuniform density in H¹[0,1] with finitely many
monotone pieces, and let l ≥ 1.327 ∫(f'²/f)^(1/3). With probability at least 1 - C/n² the best
histogram with at most l n^(1/3) bins has less than 0.82 times the loss G ∫(f|f'|)^(2/3) n^(-2/3) of
the taut string. -/
theorem best_partition (h : H1Density f) (hp : PiecewiseMonotone f)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 1.327 * ∫ x in (0:ℝ)..1, theta f x ≤ l) :
    Sure f fun n X => (n:ℝ)^(2/3:ℝ) * budgetLoss f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ <
      0.8195 * (tautG * TautString.roughness f) := by
  have hΘ := theta_int_pos h hp hne
  have hR := roughness_pos h hne
  have hG := TautRange.tautG_digits.1
  have h1 := budget_le h hp hne hl
  obtain ⟨C, hC⟩ := (budget_tendsto h (l := l) (by linarith)).2 (0.0001*TautString.roughness f)
    (by positivity)
  refine ⟨C, hC.mono fun n ⟨E, h2, h3, h4⟩ => ⟨E, h2, h3, fun X hX => ?_⟩⟩
  have h5 := (abs_le.1 (h4 X hX)).2
  have h6 := mul_lt_mul_of_pos_right hG hR
  norm_num at *
  linarith

end OracleCount.StringBins
