import RegularSecond.GoalsUnit
import Mathlib.Tactic

/-! # A bounded second derivative is enough for equal bins

A density on [0,1] that is not uniform and has a bounded second derivative satisfies the conditions (A)
and (S) of the entry on equal bins, `UnitDensity`. A Lipschitz derivative is enough
(`unit_of_lipschitz`). -/

open MeasureTheory Set
open OracleCount.RegularSecond
noncomputable section
namespace OracleCount.SmallClaims
variable {f f' f'' : ℝ → ℝ} {K : ℝ}

/-- A density on [0,1] whose derivative f' is Lipschitz there, and that is not uniform, satisfies (A)
and (S). At the ends of [0,1] the derivatives are one-sided. -/
theorem unit_of_lipschitz (h0 : ∀ x ∉ Icc (0:ℝ) 1, f x = 0) (hp : ∀ x, 0 ≤ f x)
    (hm : ∫ x in (0:ℝ)..1, f x = 1) (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hL : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f' y - f' x| ≤ K * |y - x|)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : UnitDensity f f' := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hL 0 z 1 ⟨zero_le_one, le_rfl⟩)
    simpa using this
  have hc : ContinuousOn f' (Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K, hK⟩) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    exact hL y hy x hx
  have hf : ContinuousOn f (Icc 0 1) := fun x hx => (hd x hx).continuousWithinAt
  have ftc : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t := by
    intro x hx
    have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx.2
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1 (hf.mono sub) (fun y hy => ?_)
      ((hc.mono sub).intervalIntegrable_of_Icc hx.1)]
    · ring
    · have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
      exact ((hd y (Ioo_subset_Icc_self hy')).hasDerivAt (Icc_mem_nhds hy'.1 hy'.2)).hasDerivWithinAt
  refine ⟨⟨h0, hp, hm, ?_, ftc, ?_⟩, K^2, fun t ht => ?_⟩
  · refine MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) (|f' 0| + K) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h1 := hL 0 z x hx
    rw [sub_zero, abs_of_nonneg hx.1] at h1
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (f' x) (f' 0)
    nlinarith [hx.2]
  · have hi : IntervalIntegrable (fun x => f' x^2) volume 0 1 :=
      (hc.pow 2).intervalIntegrable_of_Icc zero_le_one
    have h1 : 0 ≤ ∫ x in (0:ℝ)..1, f' x^2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
    refine h1.lt_of_ne fun h2 => ?_
    have h3 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (f' x)) hi).mp h2.symm
    have h4 : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 := by
      intro x hx
      rw [ftc x hx, intervalIntegral.integral_of_le hx.1]
      have : ∫ t in Ioc 0 x, f' t = 0 := by
        rw [Ioc_eq_empty (by norm_num : ¬ (1:ℝ) < 0), union_empty] at h3
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl) h3] with t ht
        exact pow_eq_zero_iff two_ne_zero |>.mp ht
      rw [this, add_zero]
    have h5 : ∫ x in (0:ℝ)..1, f x = f 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => f 0) fun x hx => h4 x (by rwa [uIcc_of_le zero_le_one] at hx)]
      simp
    obtain ⟨x, hx, hx'⟩ := hne
    exact hx' (by rw [h4 x hx, ← h5, hm])
  · have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1 - t) (C := (K*t)^2)
      (f := fun x => (f' (x+t) - f' x)^2) fun x hx => by
        rw [uIoc_of_le h1] at hx
        have := hL x ⟨hx.1.le, by linarith [hx.2, ht.1]⟩ (x+t) ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩
        rw [add_sub_cancel_left, abs_of_pos ht.1] at this
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine (le_abs_self _).trans (h2.trans ?_)
    rw [sub_zero, abs_of_nonneg h1, mul_pow]
    have h3 : 0 ≤ K^2*t := mul_nonneg (sq_nonneg _) ht.1.le
    nlinarith [mul_nonneg h3 ht.1.le, mul_nonneg h3 h1]

/-- **A bounded second derivative is enough.** Let f be a density on [0,1] that is not uniform, with
derivatives f' and f'' on [0,1], one-sided at the ends, and |f''| ≤ K. Then f satisfies (A) and (S). -/
theorem unit_of_second (h0 : ∀ x ∉ Icc (0:ℝ) 1, f x = 0) (hp : ∀ x, 0 ≤ f x)
    (hm : ∫ x in (0:ℝ)..1, f x = 1) (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hd2 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x)
    (hK : ∀ x ∈ Icc (0:ℝ) 1, |f'' x| ≤ K) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : UnitDensity f f' :=
  unit_of_lipschitz h0 hp hm hd (fun _ hx _ hy =>
    (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd2 hK hx hy) hne

end OracleCount.SmallClaims
