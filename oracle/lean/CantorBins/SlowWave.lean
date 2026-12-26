module

public import CantorBins.SlowShape
import Mathlib.Tactic

/-!
# A wave that is mostly -1

`Wave η u M` is a periodic function with mean zero. It is `-1` up to a set of measure `η` in each
period, and in a short part it has a high bump. If a slope is multiplied by `1 + s u(J x)`, the
slope becomes smaller by the factor `1 - s` at most places, and for large `J` the density changes
little (`wave_cancel`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins

theorem hasDerivAt_pos2 (x : ℝ) : HasDerivAt pos2 (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy using pos2_of_nonpos hy.le
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, smul_zero, sub_zero, pos2_of_nonneg le_rfl]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ ?_
    · refine Asymptotics.isBigO_of_le _ fun h => ?_
      rcases le_total h 0 with h1 | h1
      · rw [pos2_of_nonpos h1]; simp [sq_nonneg]
      · rw [pos2_of_nonneg h1]; simp
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)
  · rw [max_eq_right hx.le]
    refine (((hasDerivAt_id x).pow 2).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [lt_mem_nhds hx] with y hy using pos2_of_nonneg hy.le

theorem contDiff_pos2 : ContDiff ℝ 1 pos2 :=
  contDiff_one_iff_deriv.2 ⟨fun x => (hasDerivAt_pos2 x).differentiableAt, by
    rw [show deriv pos2 = fun x => 2 * max 0 x from funext fun x => (hasDerivAt_pos2 x).deriv]
    fun_prop⟩

theorem pos2_nonneg (x : ℝ) : 0 ≤ pos2 x := sq_nonneg _

theorem pos2_mono {x y : ℝ} (h : x ≤ y) : pos2 x ≤ pos2 y :=
  pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl h) 2

/-- **The wave.** -/
structure Wave (η : ℝ) (u : ℝ → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  germs : ∀ J : ℕ, Germs fun x => u (J * x)
  periodic : Function.Periodic u 1
  ge : ∀ t, -1 ≤ u t
  le : ∀ t, |u t| ≤ M
  top : 0 ≤ u 0
  mean : ∫ t in (0 : ℝ)..1, u t = 0
  bad : ∀ J : ℕ, 1 ≤ J → volume.real {x ∈ Icc (0 : ℝ) 1 | u (J * x) ≠ -1} ≤ η

/-- The mean of a periodic function does not change if the period is divided by `J`. -/
theorem periodic_scale {F : ℝ → ℝ} (hF : Function.Periodic F 1)
    (hi : ∀ a b : ℝ, IntervalIntegrable F volume a b) {J : ℕ} (hJ : 1 ≤ J) :
    ∫ x in (0 : ℝ)..1, F (J * x) = ∫ x in (0 : ℝ)..1, F x := by
  have h0 : (J : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left _ h0]
  have := hF.intervalIntegral_add_zsmul_eq J 0 hi
  simp only [zsmul_eq_mul, zero_add, mul_one, Int.cast_natCast] at this
  rw [mul_zero, mul_one, this]
  simp [h0]

/-- The explicit form. The bump is where `cos (2 π t) > κ`. -/
def wave (κ c t : ℝ) : ℝ := c * pos2 (Real.cos (2 * Real.pi * t) - κ) - 1

theorem wave_eq {κ c t : ℝ} (h : Real.cos (2 * Real.pi * t) ≤ κ) : wave κ c t = -1 := by
  rw [wave, pos2_of_nonpos (by linarith)]; ring

theorem exists_wave {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ κ c M : ℝ, 0 < c ∧ κ < 1 ∧ Wave η (wave κ c) M := by
  set κ := Real.cos (Real.pi * η) with hκ
  have hπ := Real.pi_pos
  have hκ1 : κ < 1 := by
    rw [hκ, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  set b : ℝ → ℝ := fun t => pos2 (Real.cos (2 * Real.pi * t) - κ) with hb
  have cb : ContDiff ℝ 1 b := contDiff_pos2.comp (by fun_prop)
  have b0 t : 0 ≤ b t := pos2_nonneg _
  have per : Function.Periodic b 1 := fun t => by
    simp only [hb, mul_add, mul_one, Real.cos_add_two_pi]
  have ble t : b t ≤ b 0 := by
    simp only [hb, mul_zero, Real.cos_zero]
    exact pos2_mono (by linarith [Real.cos_le_one (2 * Real.pi * t)])
  have hpos : 0 < ∫ t in (0 : ℝ)..1, b t := by
    refine intervalIntegral.integral_pos one_pos cb.continuous.continuousOn (fun t _ => b0 t)
      ⟨0, by simp, ?_⟩
    simp only [hb, mul_zero, Real.cos_zero]
    rw [pos2_of_nonneg (by linarith)]
    exact pow_pos (by linarith) 2
  set c := (∫ t in (0 : ℝ)..1, b t)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hpos
  have hmean : ∫ t in (0 : ℝ)..1, wave κ c t = 0 := by
    change ∫ t in (0 : ℝ)..1, (c * b t - 1) = 0
    rw [intervalIntegral.integral_sub ((cb.continuous.const_mul c).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, hc,
      inv_mul_cancel₀ hpos.ne']
    simp
  have cu : ContDiff ℝ 1 (wave κ c) := (contDiff_const.mul cb).sub contDiff_const
  have hge t : -1 ≤ wave κ c t := by
    have := mul_nonneg hc0.le (b0 t)
    change -1 ≤ c * b t - 1
    linarith
  have hle t : wave κ c t ≤ wave κ c 0 := by
    have := mul_le_mul_of_nonneg_left (ble t) hc0.le
    change c * b t - 1 ≤ c * b 0 - 1
    linarith
  have hpu : Function.Periodic (wave κ c) 1 := fun t => by
    change c * b (t + 1) - 1 = c * b t - 1
    rw [per t]
  have htop : 0 ≤ wave κ c 0 := by
    have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (cu.continuous.intervalIntegrable 0 1) (intervalIntegrable_const (c := wave κ c 0))
      fun t _ => hle t
    rw [hmean] at this
    simpa using this
  refine ⟨κ, c, wave κ c 0 + 1, hc0, hκ1, cu, fun J => ?_, hpu, hge,
    fun t => abs_le.2 ⟨by linarith [hge t], by linarith [hle t]⟩, htop, hmean, fun J hJ => ?_⟩
  · have a1 : Germs fun x : ℝ => Real.cos (2 * Real.pi * (J * x)) - κ :=
      germs_of_analytic fun x => by fun_prop
    have a2 := ((germs_const c).mul a1.pos2).add (germs_const (-1))
    exact a2
  · -- the measure of the bump
    set S : Set ℝ := {t | wave κ c t ≠ -1}
    have mS : MeasurableSet S := (cu.continuous.measurable (measurableSet_singleton _)).compl
    set F : ℝ → ℝ := S.indicator fun _ => 1
    have hF : Function.Periodic F 1 := fun t => by
      have : (t + 1 ∈ S) = (t ∈ S) := by simp only [S, mem_ofPred_eq, hpu t]
      change S.indicator _ _ = S.indicator _ _
      by_cases h : t ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (this ▸ h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (this ▸ h)]
    have iF (a b : ℝ) : IntervalIntegrable F volume a b :=
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
        (measurable_const.indicator mS).aestronglyMeasurable
        (.of_forall fun x => norm_indicator_le_norm_self _ _)
    have e (K : ℕ) : volume.real {x ∈ Icc (0 : ℝ) 1 | wave κ c (K * x) ≠ -1} =
        ∫ x in (0 : ℝ)..1, F (K * x) := by
      have m1 : MeasurableSet {x : ℝ | (K : ℝ) * x ∈ S} := (measurable_const_mul (K : ℝ)) mS
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      have : (fun x => F (K * x)) = {x : ℝ | (K : ℝ) * x ∈ S}.indicator fun _ => 1 := by
        ext x; simp only [F, indicator, mem_ofPred_eq]; split_ifs <;> rfl
      rw [this, integral_indicator m1, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply m1, inter_comm]
      rfl
    have e1 := e 1
    simp only [Nat.cast_one, one_mul] at e1
    rw [e J, periodic_scale hF iF hJ, ← e1]
    have hsub : {x ∈ Icc (0 : ℝ) 1 | wave κ c x ≠ -1} ⊆ Icc 0 (η / 2) ∪ Icc (1 - η / 2) 1 := by
      rintro x ⟨hx, h2⟩
      by_contra h3
      simp only [mem_union, mem_Icc, not_or, not_and, not_le] at h3
      have h4 := h3.1 hx.1
      have h5 : x < 1 - η / 2 := by
        by_contra! h6
        exact absurd (h3.2 h6) (not_lt.2 hx.2)
      refine h2 (wave_eq ?_)
      rcases le_total x (1 / 2) with h6 | h6
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
      · rw [← Real.cos_two_pi_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    refine (measureReal_mono hsub (measure_union_lt_top (by simp) (by simp)).ne).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
    linarith

/-- **Fast waves cancel.** -/
theorem wave_cancel {η M : ℝ} {u : ℝ → ℝ} (hu : Wave η u M) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {ε : ℝ} (hε : 0 < ε) : ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ x ∈ Icc (0 : ℝ) 1,
      |∫ t in (0 : ℝ)..x, g t * u (J * t)| ≤ ε := by
  have cu := hu.smooth.continuous
  set U : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, u s with hU
  have dU t : HasDerivAt U (u t) t := intervalIntegral.integral_hasDerivAt_right
    (cu.intervalIntegrable _ _) (cu.stronglyMeasurableAtFilter _ _) cu.continuousAt
  have cU : Continuous U := continuous_iff_continuousAt.2 fun t => (dU t).continuousAt
  have pU : Function.Periodic U 1 := fun t => by
    have h1 := hu.periodic.intervalIntegral_add_eq t 0
    rw [zero_add, hu.mean] at h1
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (cu.intervalIntegrable 0 t) (cu.intervalIntegrable t (t + 1))
    simp only [hU]
    linarith
  obtain ⟨A, hA⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (pU.isBounded_of_continuous one_ne_zero cU)
  have hA t : |U t| ≤ A := by simpa using hA (mem_range_self t)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have cg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hg.continuous.continuousOn
  obtain ⟨G', hG'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    cg'.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 (by simp))
  have hG0' : 0 ≤ G' := (norm_nonneg _).trans (hG' 0 (by simp))
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ((G * A + G' * A) / ε)
  refine ⟨J₀, fun J hJ x hx => ?_⟩
  have hJε : (G * A + G' * A) / ε < J := hJ₀.trans_le (by exact_mod_cast hJ)
  have hJ0 : (0 : ℝ) < J := (by positivity : (0 : ℝ) ≤ (G * A + G' * A) / ε).trans_lt hJε
  have dV t : HasDerivAt (fun t => U (J * t) / J) (u (J * t)) t := by
    have h1 := (dU (J * t)).comp t ((hasDerivAt_id t).const_mul (J : ℝ))
    refine (h1.div_const (J : ℝ)).congr_deriv ?_
    field_simp
  have hV t : |U (J * t) / J| ≤ A / J := by
    rw [abs_div, abs_of_pos hJ0]; exact div_le_div_of_nonneg_right (hA _) hJ0.le
  have ip := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := x) (u := g)
    (v := fun t => U (J * t) / J) (u' := deriv g) (v' := fun t => u (J * t))
    (fun t _ => (hg.differentiable one_ne_zero t).hasDerivAt) (fun t _ => dV t)
    (cg'.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t => u (J * t)).intervalIntegrable _ _)
  have h0 : U (J * 0) = 0 := by simp [hU]
  rw [ip, h0, zero_div, mul_zero, sub_zero]
  have h1 : |g x * (U (J * x) / J)| ≤ G * (A / J) := by
    rw [abs_mul]; exact mul_le_mul (hG x hx) (hV x) (abs_nonneg _) hG0
  have h2 : |∫ t in (0 : ℝ)..x, deriv g t * (U (J * t) / J)| ≤ G' * (A / J) := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := G' * (A / J)) (f := fun t => deriv g t * (U (J * t) / J)) fun t ht => by
        rw [uIoc_of_le hx.1] at ht
        rw [norm_mul]
        exact mul_le_mul (hG' t ⟨ht.1.le, ht.2.trans hx.2⟩) (hV t) (norm_nonneg _) hG0'
    rw [sub_zero, abs_of_nonneg hx.1] at h3
    exact h3.trans (mul_le_of_le_one_right (by positivity) hx.2)
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [div_lt_iff₀ hε] at hJε
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ hJ0]
  linarith

end CantorBins
