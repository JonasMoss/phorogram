module

public import HalfRisk.Basic

/-! # A density on the line that agrees with f on an interval

For 0 ≤ a ≤ b there is a density in H¹(ℝ) that equals f on [a,b], if the mass near [a,b] is at
most one. It is f(max(0,x)) times a trapezoid, plus a multiple of a tent to the right of the
trapezoid. -/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open LineRisk SharpRisk
variable {f : ℝ → ℝ} {a b r : ℝ}

/-! ### Constant extension to the left -/

/-- f on [0,∞) and f(0) on the left. -/
def ext (f : ℝ → ℝ) (x : ℝ) : ℝ := f (max 0 x)

theorem ext_eq {x : ℝ} (hx : 0 ≤ x) : ext f x = f x := by rw [ext, max_eq_right hx]

theorem ext_nonneg (h : HalfH1 f) (x : ℝ) : 0 ≤ ext f x := h.nonneg _ (le_max_left _ _)

/-- The slope of f on (0,∞). -/
def slope (f : ℝ → ℝ) : ℝ → ℝ := (Ioi (0:ℝ)).indicator (deriv f)

theorem slope_sq (h : HalfH1 f) : Integrable fun x => slope f x ^ 2 := by
  have h1 : IntegrableOn (fun x => deriv f x ^ 2) (Ioi 0) := h.deriv_sq.mono_set Ioi_subset_Ici_self
  refine (h1.integrable_indicator measurableSet_Ioi).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [slope, hx]

theorem slope_int (h : HalfH1 f) (a b : ℝ) : IntervalIntegrable (slope f) volume a b := by
  have h1 : MemLp (slope f) 2 volume := (memLp_two_iff_integrable_sq
    ((measurable_deriv f).indicator measurableSet_Ioi).aestronglyMeasurable).mpr (slope_sq h)
  have h2 : LocallyIntegrable (slope f) volume := h1.locallyIntegrable (by norm_num)
  exact (h2.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem ext_ftc (h : HalfH1 f) (x : ℝ) : f 0 + ∫ t in (0:ℝ)..x, slope f t = ext f x := by
  rcases le_total 0 x with hx | hx
  · have h1 : ∫ t in (0:ℝ)..x, slope f t = ∫ t in (0:ℝ)..x, deriv f t := by
      rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => indicator_of_mem ht.1 _
    rw [h1, (h.ac x hx).integral_deriv_eq_sub, ext_eq hx]; ring
  · have h1 : ∫ t in (0:ℝ)..x, slope f t = 0 := by
      rw [intervalIntegral.integral_of_ge hx, neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        indicator_of_notMem (notMem_Ioi.mpr ht.2) _
    rw [h1, ext, max_eq_left hx, add_zero]

theorem ext_ac (h : HalfH1 f) (a b : ℝ) : AbsolutelyContinuousOnInterval (ext f) a b := by
  have h1 := (slope_int h a b).absolutelyContinuousOnInterval_intervalIntegral (c := a)
    left_mem_uIcc
  have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => ext f a) a b :=
    ((LipschitzWith.const (ext f a)).lipschitzOnWith).absolutelyContinuousOnInterval
  refine (h2.add h1).congr fun y _ => ?_
  have h3 := intervalIntegral.integral_add_adjacent_intervals (slope_int h 0 a) (slope_int h a y)
  simp only [Pi.add_apply]
  rw [← ext_ftc h y, ← ext_ftc h a, ← h3]; ring

theorem ext_cont (h : HalfH1 f) : Continuous (ext f) := continuous_iff_continuousAt.mpr fun x => by
  have h1 := (ext_ac h (x-1) (x+1)).continuousOn
  rw [uIcc_of_le (by linarith)] at h1
  exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem ext_deriv {x : ℝ} (hx : x ≠ 0) : deriv (ext f) x = slope f x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [slope, indicator_of_notMem (notMem_Ioi.mpr h.le)]
    have h1 : ext f =ᶠ[𝓝 x] fun _ => f 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [ext, max_eq_left (le_of_lt hy)]
    rw [h1.deriv_eq, deriv_const]
  · rw [slope, indicator_of_mem (mem_Ioi.mpr h)]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy using ext_eq (le_of_lt hy)

/-! ### The trapezoid -/

/-- Equal to 1 on [a,b], zero outside (a-r,b+r), linear in between. -/
def trap (a b r x : ℝ) : ℝ := max 0 (min 1 (min (r⁻¹*(x-(a-r))) (r⁻¹*(b+r-x))))

theorem trap_mem (a b r x : ℝ) : trap a b r x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem trap_one (hr : 0 < r) {x : ℝ} (hx : x ∈ Icc a b) : trap a b r x = 1 := by
  have h1 : 1 ≤ r⁻¹*(x-(a-r)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hr]; linarith [hx.1]
  have h2 : 1 ≤ r⁻¹*(b+r-x) := by
    rw [inv_mul_eq_div, le_div_iff₀ hr]; linarith [hx.2]
  rw [trap, min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

theorem trap_zero (hr : 0 < r) {x : ℝ} (hx : x ∉ Ioo (a-r) (b+r)) : trap a b r x = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases not_and_or.mp hx with h | h
  · exact (min_le_left _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (by linarith [not_lt.mp h]))
  · exact (min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (by linarith [not_lt.mp h]))

theorem trap_lipschitz (a b : ℝ) (hr : 0 < r) :
    LipschitzWith (Real.toNNReal r⁻¹) (trap a b r) := by
  have h1 := ((lipschitz_mul (Real.toNNReal r⁻¹) (a-r)).min
    (lipschitz_neg (Real.toNNReal r⁻¹) (b+r))).const_min 1 |>.const_max 0
  rw [max_self] at h1
  simp only [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)] at h1
  exact h1

/-! ### The density -/

theorem tent_left {y : ℝ} (hy : y ≤ 0) : tent y = 0 := max_eq_left ((min_le_left _ _).trans hy)

/-- The trapezoid times f, plus κ times a tent on [b+r,b+r+1/8]. -/
def lift (f : ℝ → ℝ) (a b r κ x : ℝ) : ℝ := ext f x * trap a b r x + κ * tent (x-(b+r))

theorem lift_eq (hr : 0 < r) (κ : ℝ) {x : ℝ} (hx : x ∈ Icc a b) : lift f a b r κ x = ext f x := by
  rw [lift, trap_one hr hx, tent_left (by linarith [hx.2])]; ring

theorem lift_zero (hr : 0 < r) (κ : ℝ) (hab : a ≤ b) {x : ℝ} (hx : x ∉ Icc (a-r) (b+r+1/8)) :
    lift f a b r κ x = 0 := by
  have h1 : tent (x-(b+r)) = 0 := by
    rcases not_and_or.mp hx with h | h
    · exact tent_left (by linarith [not_le.mp h])
    · exact tent_zero (by linarith [not_le.mp h])
  rw [lift, trap_zero hr fun h => hx ⟨h.1.le, by linarith [h.2]⟩, h1]; ring

theorem shift_lipschitz (c : ℝ) : LipschitzWith 1 fun x => tent (x-c) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa using tent_lipschitz.dist_le_mul (x-c) (y-c)

theorem lift_ac (h : HalfH1 f) (hr : 0 < r) (κ u v : ℝ) :
    AbsolutelyContinuousOnInterval (lift f a b r κ) u v :=
  ((ext_ac h u v).mul (trap_lipschitz a b hr).lipschitzOnWith.absolutelyContinuousOnInterval).add
    ((shift_lipschitz (b+r)).lipschitzOnWith.absolutelyContinuousOnInterval.const_mul κ)

theorem lift_deriv_sq (h : HalfH1 f) (hr : 0 < r) (hab : a ≤ b) (κ : ℝ) :
    Integrable fun x => deriv (lift f a b r κ) x ^ 2 := by
  have hs : Function.support (fun x => deriv (lift f a b r κ) x ^ 2) ⊆
      Icc (a-r) (b+r+1/8) := fun x hx => by
    by_contra h0
    refine hx ?_
    have h1 : lift f a b r κ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h0] with y hy using lift_zero hr κ hab hy
    simp only [h1.deriv_eq, deriv_const]; norm_num
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  have hc := ext_cont h
  have hb : IntegrableOn (fun x => 3*(slope f x ^ 2 + r⁻¹^2 * ext f x ^ 2 + κ^2))
      (Icc (a-r) (b+r+1/8)) :=
    ((((slope_sq h).integrableOn).add (by fun_prop : Continuous fun x =>
      r⁻¹^2 * ext f x ^ 2).integrableOn_Icc).add (by fun_prop :
        Continuous fun _ : ℝ => κ^2).integrableOn_Icc).const_mul 3
  refine hb.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable (ae_restrict_of_ae ?_)
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := Measure.ae_ne volume 0
  have h1 : ∀ᵐ x, DifferentiableAt ℝ (ext f) x := by
    have h2 : ∀ N : ℕ, ∀ᵐ x, x ∈ uIcc (-(N:ℝ)) N → DifferentiableAt ℝ (ext f) x := fun N =>
      (ext_ac h _ _).ae_differentiableAt
    filter_upwards [ae_all_iff.mpr h2] with x hx
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact hx N (by rw [uIcc_of_le (by linarith [abs_nonneg x])]; exact abs_le.mp hN)
  filter_upwards [h0, h1, (trap_lipschitz a b hr).ae_differentiableAt_real,
    (shift_lipschitz (b+r)).ae_differentiableAt_real] with x h0 h1 h2 h3
  have h4 : deriv (lift f a b r κ) x = slope f x * trap a b r x + ext f x * deriv (trap a b r) x +
      κ * deriv (fun x => tent (x-(b+r))) x := by
    rw [← ext_deriv h0]
    exact ((h1.hasDerivAt.mul h2.hasDerivAt).add (h3.hasDerivAt.const_mul κ)).deriv
  have h5 : |deriv (trap a b r) x| ≤ r⁻¹ := by
    have := norm_deriv_le_of_lipschitz (x₀ := x) (trap_lipschitz a b hr)
    rwa [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)] at this
  have h6 : |deriv (fun x => tent (x-(b+r))) x| ≤ 1 := by
    simpa using norm_deriv_le_of_lipschitz (x₀ := x) (shift_lipschitz (b+r))
  rw [Real.norm_of_nonneg (sq_nonneg _), h4]
  have h7 : (slope f x * trap a b r x)^2 ≤ slope f x ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (trap_mem a b r x).1 (trap_mem a b r x).2)
  have h8 : (ext f x * deriv (trap a b r) x)^2 ≤ r⁻¹^2 * ext f x ^ 2 := by
    have h9 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs] at h9
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
  have h9 : (κ * deriv (fun x => tent (x-(b+r))) x)^2 ≤ κ^2 := by
    have h9 := pow_le_pow_left₀ (abs_nonneg _) h6 2
    rw [sq_abs, one_pow] at h9
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) h9
  set p := slope f x * trap a b r x
  set q := ext f x * deriv (trap a b r) x
  set t := κ * deriv (fun x => tent (x-(b+r))) x
  nlinarith [sq_nonneg (p-q), sq_nonneg (p-t), sq_nonneg (q-t)]

/-- **Extension.** The mass near [a,b] is at most one, so the tent can carry the rest. -/
theorem exists_line (h : HalfH1 f) (hab : a ≤ b) (hr : 0 < r)
    (hm : ∫ x in a-r..b+r, ext f x ≤ 1) : ∃ F, LineH1 F ∧ ∀ x ∈ Icc a b, F x = ext f x := by
  have hc := ext_cont h
  have htr := (trap_lipschitz a b hr).continuous
  have hte := (shift_lipschitz (b+r)).continuous
  have hsupp {u : ℝ → ℝ} (hu : ∀ x ∉ Icc (a-r) (b+r+1/8), u x = 0) : HasCompactSupport u :=
    HasCompactSupport.intro isCompact_Icc fun x hx => hu x hx
  have hi1 : Integrable fun x => ext f x * trap a b r x :=
    (hc.mul htr).integrable_of_hasCompactSupport (hsupp fun x hx => mul_eq_zero_of_right _
      (trap_zero hr fun h => hx ⟨h.1.le, by linarith [h.2]⟩))
  have hi2 : Integrable fun x => tent (x-(b+r)) :=
    hte.integrable_of_hasCompactSupport (hsupp fun x hx => by
      rcases not_and_or.mp hx with h | h
      · exact tent_left (by linarith [not_le.mp h])
      · exact tent_zero (by linarith [not_le.mp h]))
  have hI : ∫ x, ext f x * trap a b r x ≤ 1 := by
    have hs : Function.support (fun x => ext f x * trap a b r x) ⊆ Ioc (a-r) (b+r) :=
      fun x hx => by
        by_contra h0
        exact hx (by simp only [trap_zero hr fun h => h0 (Ioo_subset_Ioc_self h), mul_zero])
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
    refine le_trans (intervalIntegral.integral_mono_on (by linarith)
      ((hc.mul htr).intervalIntegrable _ _) (hc.intervalIntegrable _ _) fun x _ => ?_) hm
    exact mul_le_of_le_one_right (ext_nonneg h x) (trap_mem a b r x).2
  have hT : 0 < ∫ x, tent (x-(b+r)) := by
    rw [integral_sub_right_eq_self (μ := volume) tent (b+r)]
    have hs : Function.support tent ⊆ Ioc 0 1 := fun x hx => by
      by_contra h0
      rcases not_and_or.mp h0 with h | h
      · exact hx (tent_left (not_lt.mp h))
      · exact hx (tent_zero (by linarith [not_le.mp h]))
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
    exact tent_mass
  set I := ∫ x, ext f x * trap a b r x
  set κ := (1-I)/∫ x, tent (x-(b+r))
  have hκ : 0 ≤ κ := div_nonneg (by linarith) hT.le
  have hF : Continuous (lift f a b r κ) := (hc.mul htr).add (continuous_const.mul hte)
  have hFs := hsupp fun x hx => lift_zero (f := f) hr κ hab hx
  refine ⟨lift f a b r κ, ⟨⟨fun x => ?_, hF.integrable_of_hasCompactSupport hFs, ?_,
    (hF.pow 2).integrable_of_hasCompactSupport (hsupp fun x hx => by
      rw [Pi.pow_apply, lift_zero hr κ hab hx]; norm_num)⟩, lift_ac h hr κ,
    lift_deriv_sq h hr hab κ⟩, fun x hx => lift_eq hr κ hx⟩
  · exact add_nonneg (mul_nonneg (ext_nonneg h x) (trap_mem a b r x).1)
      (mul_nonneg hκ (tent_nonneg _))
  · have h1 : ∫ x, lift f a b r κ x = I + ∫ x, κ * tent (x-(b+r)) :=
      integral_add hi1 (hi2.const_mul κ)
    rw [h1, integral_const_mul, div_mul_cancel₀ _ hT.ne']
    ring

/-- The slopes agree inside [a,b]. -/
theorem deriv_agree {F : ℝ → ℝ} (ha : 0 ≤ a) (hF : ∀ x ∈ Icc a b, F x = ext f x) {x : ℝ}
    (hx : x ∈ Ioo a b) : deriv F x = deriv f x := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [hF y (Ioo_subset_Icc_self hy), ext_eq (ha.trans hy.1.le)]

/-- Intervals in [0,∞) have mass at most one. -/
theorem ext_mass (h : HalfH1 f) (ha : 0 ≤ a) (hab : a ≤ b) : ∫ x in a..b, ext f x ≤ 1 := by
  rw [intervalIntegral.integral_of_le hab, ← h.total,
    setIntegral_congr_fun measurableSet_Ioc fun x (hx : x ∈ Ioc a b) =>
      ext_eq (f := f) (ha.trans hx.1.le)]
  exact setIntegral_mono_set h.integrable
    ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ h.nonneg))
    (Eventually.of_forall fun x hx => ha.trans hx.1.le)

end OracleCount.HalfRisk
