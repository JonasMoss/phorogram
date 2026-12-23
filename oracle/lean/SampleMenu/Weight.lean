module

public import SampleMenu.BestFit
public import ScoreWeight.Upper

/-! # The placement computed from a pilot

`weight u` is the score weight of the positive part of u, and `mixOf u η` its density with a uniform
share η. It is a placement for every absolutely continuous u. `weight_near`: the weights of u and f
are close in L¹ if the functions and their slopes are. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral ScoreWeight
variable {f u : ℝ → ℝ} {η : ℝ}

/-- The score weight of the positive part of u. -/
def weight (u : ℝ → ℝ) (x : ℝ) : ℝ := (max (u x) 0)^(1/3:ℝ) * |deriv u x|^(2/3:ℝ)

/-- The score weight as a density, mixed with a uniform share η. It is the uniform density if the
weight is zero. -/
def mixOf (u : ℝ → ℝ) (η x : ℝ) : ℝ := if ∫ x in (0:ℝ)..1, weight u x = 0 then 1
  else (1-η) * (weight u x / ∫ x in (0:ℝ)..1, weight u x) + η

theorem weight_nonneg (u : ℝ → ℝ) (x : ℝ) : 0 ≤ weight u x := by unfold weight; positivity

theorem mean_ineq {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 < τ) :
    a^(1/3:ℝ) * b^(2/3:ℝ) ≤ a/τ^2 + τ*b := by
  have h1 : 0 ≤ a/τ^2 := by positivity
  have h2 : 0 ≤ τ*b := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (show (0:ℝ) ≤ 1/3 by norm_num)
    (show (0:ℝ) ≤ 2/3 by norm_num) h1 h2 (by norm_num)
  have e : (a/τ^2)^(1/3:ℝ) * (τ*b)^(2/3:ℝ) = a^(1/3:ℝ) * b^(2/3:ℝ) := by
    rw [Real.div_rpow ha (by positivity), Real.mul_rpow hτ.le hb, ← Real.rpow_natCast τ 2,
      ← Real.rpow_mul hτ.le]
    have : τ^(((2:ℕ):ℝ)*(1/3)) = τ^(2/3:ℝ) := by norm_num
    rw [this]
    have : τ^(2/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
    field_simp
  rw [e] at h
  linarith

theorem rpow_diff {p a b : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a^p - b^p| ≤ |a - b|^p := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge h)
  have h1 := Real.rpow_add_le_add_rpow (sub_nonneg.2 h) hb hp hp1
  rw [sub_add_cancel] at h1
  rw [abs_of_nonneg (sub_nonneg.2 h),
    abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb h hp))]
  linarith

/-- The pointwise comparison. -/
theorem weight_point {a b a' b' τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) : |(max a' 0)^(1/3:ℝ) * |b'|^(2/3:ℝ) - a^(1/3:ℝ) * |b|^(2/3:ℝ)| ≤
      (|a'-a| + |b'-b|)/τ^2 + τ*(|b'-b| + |b| + a) := by
  have h1 := rpow_diff (p := 1/3) (by norm_num) (by norm_num) (le_max_right a' 0) ha
  have h2 := rpow_diff (p := 2/3) (by norm_num) (by norm_num) (abs_nonneg b') (abs_nonneg b)
  have h3 : |max a' 0 - a| ≤ |a' - a| := by
    have := abs_max_sub_max_le_abs a' a 0
    rwa [max_eq_left ha] at this
  have h4 := abs_abs_sub_abs_le_abs_sub b' b
  have h5 : |b'| ≤ |b'-b| + |b| := by simpa using abs_add_le (b'-b) b
  have k1 := h1.trans (Real.rpow_le_rpow (abs_nonneg _) h3 (by norm_num : (0:ℝ) ≤ 1/3))
  have k2 := h2.trans (Real.rpow_le_rpow (abs_nonneg _) h4 (by norm_num : (0:ℝ) ≤ 2/3))
  have m1 := mean_ineq (abs_nonneg (a'-a)) (abs_nonneg b') hτ
  -- the second product, with the roles of the two factors as in `mean_ineq`
  have m2 : a^(1/3:ℝ) * |b'-b|^(2/3:ℝ) ≤ |b'-b|/τ^2 + τ*a := by
    have hq : 0 < √τ := Real.sqrt_pos.2 hτ
    have h := mean_ineq ha (abs_nonneg (b'-b)) (show 0 < 1/√τ by positivity)
    have e1 : a/(1/√τ)^2 = τ*a := by rw [div_pow, Real.sq_sqrt hτ.le]; field_simp
    have e2 : 1/√τ ≤ 1/τ^2 := by
      refine one_div_le_one_div_of_le (by positivity) (Real.le_sqrt_of_sq_le ?_)
      calc (τ^2)^2 = τ^3 * τ := by ring
        _ ≤ 1 * τ := mul_le_mul_of_nonneg_right (pow_le_one₀ hτ.le hτ1) hτ.le
        _ = τ := one_mul _
    have e3 := mul_le_mul_of_nonneg_right e2 (abs_nonneg (b'-b))
    rw [e1] at h
    have e4 : 1/τ^2 * |b'-b| = |b'-b|/τ^2 := by ring
    linarith
  have e : (max a' 0)^(1/3:ℝ) * |b'|^(2/3:ℝ) - a^(1/3:ℝ) * |b|^(2/3:ℝ) =
      ((max a' 0)^(1/3:ℝ) - a^(1/3:ℝ)) * |b'|^(2/3:ℝ) +
        a^(1/3:ℝ) * (|b'|^(2/3:ℝ) - |b|^(2/3:ℝ)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |b'|^(2/3:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ a^(1/3:ℝ))]
  have n1 := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ |b'|^(2/3:ℝ))
  have n2 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ a^(1/3:ℝ))
  have n3 := mul_le_mul_of_nonneg_left h5 hτ.le
  have n4 : (|a'-a| + |b'-b|)/τ^2 = |a'-a|/τ^2 + |b'-b|/τ^2 := add_div _ _ _
  rw [n4]
  linarith

theorem weight_eq (h : H1Density f) : ∀ᵐ x ∂unitVol, weight f x = scoreW f x := by
  filter_upwards [h1_ae h] with x hx
  rw [weight, max_eq_left hx.1, scoreW]

theorem weight_int (hu : AbsolutelyContinuousOnInterval u 0 1) :
    IntervalIntegrable (weight u) volume 0 1 := by
  have h1 := hu.intervalIntegrable_deriv
  have h2 : IntervalIntegrable u volume 0 1 := hu.continuousOn.intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 h2 ⊢
  refine (h2.abs.add h1.abs).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((((h2.aestronglyMeasurable.aemeasurable).sup_const 0).pow_const _).mul
      (h1.abs.aestronglyMeasurable.aemeasurable.pow_const _)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (weight_nonneg u x)]
    have h3 := mean_ineq (le_max_right (u x) 0) (abs_nonneg (deriv u x)) one_pos
    have h4 : max (u x) 0 ≤ |u x| := max_le (le_abs_self _) (abs_nonneg _)
    simp only [Pi.add_apply]
    unfold weight
    linarith

theorem weight_mass (h : H1Density f) : ∫ x in (0:ℝ)..1, weight f x = scoreJ f := by
  rw [scoreJ_eq, intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (weight_eq h)

/-- The weights are close in L¹ if the functions and their slopes are. -/
theorem weight_near (h : H1Density f) (hu : AbsolutelyContinuousOnInterval u 0 1) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) : ∫ x in (0:ℝ)..1, |weight u x - weight f x| ≤
      ((∫ x in (0:ℝ)..1, |u x - f x|) + ∫ x in (0:ℝ)..1, |deriv u x - deriv f x|)/τ^2 +
        τ*((∫ x in (0:ℝ)..1, |deriv u x - deriv f x|) + (∫ x in (0:ℝ)..1, |deriv f x|) + 1) := by
  have i1 : IntervalIntegrable (fun x => |u x - f x|) volume 0 1 :=
    (hu.continuousOn.intervalIntegrable.sub h.ac.continuousOn.intervalIntegrable).abs
  have i2 : IntervalIntegrable (fun x => |deriv u x - deriv f x|) volume 0 1 :=
    (hu.intervalIntegrable_deriv.sub h.ac.intervalIntegrable_deriv).abs
  have i3 : IntervalIntegrable (fun x => |deriv f x|) volume 0 1 :=
    h.ac.intervalIntegrable_deriv.abs
  have i4 : IntervalIntegrable f volume 0 1 := h.ac.continuousOn.intervalIntegrable
  have hm := h.mass
  suffices H : ∫ x in (0:ℝ)..1, |weight u x - weight f x| ≤
      ((∫ x in (0:ℝ)..1, |u x - f x|) + ∫ x in (0:ℝ)..1, |deriv u x - deriv f x|)/τ^2 +
        τ*((∫ x in (0:ℝ)..1, |deriv u x - deriv f x|) + (∫ x in (0:ℝ)..1, |deriv f x|) +
          ∫ x in (0:ℝ)..1, f x) by rwa [hm] at H
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add i2 i3,
    ← intervalIntegral.integral_add (i2.add i3) i4, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((i1.add i2).div_const _) (((i2.add i3).add i4).const_mul _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((weight_int hu).sub (weight_int h.ac)).abs
    (((i1.add i2).div_const _).add (((i2.add i3).add i4).const_mul _)) fun x hx => ?_
  have := weight_point (a' := u x) (b := deriv f x) (b' := deriv u x) (h.nonneg x hx) hτ hτ1
  simpa only [weight, max_eq_left (h.nonneg x hx)] using this

/-- `mixOf` is a placement for every pilot. -/
theorem mixOf_placement (hu : AbsolutelyContinuousOnInterval u 0 1) (hη : η ≤ 1) :
    Placement (mixOf u η) η := by
  by_cases h0 : ∫ x in (0:ℝ)..1, weight u x = 0
  · have e : mixOf u η = fun _ => 1 := by funext x; rw [mixOf, ite_eq_left h0]
    rw [e]
    exact ⟨intervalIntegrable_const, ae_of_all _ fun _ => hη, by simp⟩
  · have e : mixOf u η = mixed (weight u) η := by funext x; rw [mixOf, ite_eq_right h0, mixed]
    rw [e]
    exact mixed_placement (weight_int hu) (ae_of_all _ (weight_nonneg u))
      ((intervalIntegral.integral_nonneg_of_forall zero_le_one (weight_nonneg u)).lt_of_ne
        (Ne.symm h0)) hη

/-- Placements of close weights are close. -/
theorem mixOf_near (h : H1Density f) (hJ : 0 < scoreJ f)
    (hu : AbsolutelyContinuousOnInterval u 0 1) (h0 : 0 ≤ η) (hη : η ≤ 1)
    (hd : ∫ x in (0:ℝ)..1, |weight u x - weight f x| < scoreJ f) :
    l1 (mixOf u η) (mixOf f η) ≤
      2 * (∫ x in (0:ℝ)..1, |weight u x - weight f x|) / scoreJ f := by
  have hm := weight_mass h
  have h1 : 0 < ∫ x in (0:ℝ)..1, weight u x := by
    have k1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => weight u x - weight f x) (zero_le_one (α := ℝ))
    rw [intervalIntegral.integral_sub (weight_int hu) (weight_int h.ac), hm] at k1
    linarith [neg_abs_le ((∫ x in (0:ℝ)..1, weight u x) - scoreJ f)]
  have e1 : mixOf u η = mixed (weight u) η := by funext x; rw [mixOf, ite_eq_right h1.ne', mixed]
  have e2 : mixOf f η = mixed (weight f) η := by
    funext x; rw [mixOf, ite_eq_right (hm ▸ hJ).ne', mixed]
  have := mixed_l1 (weight_int h.ac) (weight_int hu) (ae_of_all _ (weight_nonneg u))
    (hm ▸ hJ) h1 h0 hη
  rw [hm] at this
  rw [l1, e1, e2]
  exact this

theorem mixOf_eq (h : H1Density f) (hJ : 0 < scoreJ f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    mixOf f η x = (1-η) * scoreDens f x + η := by
  have hm := weight_mass h
  rw [mixOf, ite_eq_right (hm ▸ hJ).ne', hm, weight, max_eq_left (h.nonneg x hx), scoreDens]

end OracleCount.SampleMenu
