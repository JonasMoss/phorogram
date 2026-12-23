module

public import LineThreshold.Basic

/-! # A density on [0,1] for a window [u,v]

The window [u,v] with p(u) > 0 has mass at most one. The rest of the mass goes on an interval to the
left of u, where the density is constant with the value p(u). The whole interval is mapped to [0,1].
The new density is in H¹[0,1], and it adds nothing to the integral in the limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
open LineRisk HalfRisk SharpRisk
variable {f p : ℝ → ℝ} {D : Set ℝ} {u v o W l : ℝ}

/-- The density p in [u,v], continued by constants. -/
def clamp (p : ℝ → ℝ) (u v x : ℝ) : ℝ := p (max u (min x v))

theorem clamp_eq {x : ℝ} (hx : x ∈ Icc u v) : clamp p u v x = p x := by
  rw [clamp, min_eq_left hx.2, max_eq_right hx.1]

theorem clamp_left (huv : u ≤ v) {x : ℝ} (hx : x ≤ u) : clamp p u v x = p u := by
  rw [clamp, min_eq_left (hx.trans huv), max_eq_left hx]

theorem clamp_cont (hp : ContinuousOn p (Icc u v)) (huv : u ≤ v) : Continuous (clamp p u v) :=
  hp.comp_continuous (by fun_prop) fun x => ⟨le_max_left _ _, max_le huv (min_le_right _ _)⟩

/-- The slope on [u,v] and zero elsewhere. -/
def bump (p : ℝ → ℝ) (u v : ℝ) : ℝ → ℝ := (Ioc u v).indicator (deriv p)

theorem Setting.cont (h : Setting D p) (hu : u ∈ D) (huv : u ≤ v) : ContinuousOn p (Icc u v) := by
  have := (h.ac u hu v huv).continuousOn
  rwa [uIcc_of_le huv] at this

theorem Setting.bump_int (h : Setting D p) (hu : u ∈ D) (huv : u ≤ v) :
    Integrable (bump p u v) ∧ Integrable fun x => bump p u v x ^ 2 := by
  constructor
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
      (h.ac u hu v huv).intervalIntegrable_deriv).integrable_indicator measurableSet_Ioc
  · have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
      (h.deriv_sq u hu v huv)).integrable_indicator measurableSet_Ioc
    refine h1.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc u v <;> simp [bump, hx]

theorem Setting.clamp_ftc (h : Setting D p) (hu : u ∈ D) (huv : u ≤ v) {a x : ℝ} (ha : a ≤ u)
    (hax : a ≤ x) (hx : x ≤ v) : clamp p u v x = p u + ∫ t in a..x, bump p u v t := by
  have hi := (h.bump_int hu huv).1
  have h0 (b : ℝ) (hb : b ≤ u) (hab : a ≤ b) : ∫ t in a..b, bump p u v t = 0 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
      indicator_of_notMem (fun h1 : t ∈ Ioc u v => (ht.2.trans hb).not_gt h1.1) _
  rcases le_total x u with h1 | h1
  · rw [clamp_left huv h1, h0 x h1 hax, add_zero]
  · rw [clamp_eq ⟨h1, hx⟩, ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := a) (b := u)) hi.intervalIntegrable, h0 u le_rfl ha, zero_add]
    have h2 : ∫ t in u..x, bump p u v t = ∫ t in u..x, deriv p t := by
      rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        indicator_of_mem (show t ∈ Ioc u v from ⟨ht.1, ht.2.trans hx⟩) _
    rw [h2, (h.ac u hu x h1).integral_deriv_eq_sub]; ring

/-- The new density. -/
def unitFun (p : ℝ → ℝ) (u v o W y : ℝ) : ℝ := W * clamp p u v (o+W*y)

theorem unitFun_agree (hp : ContinuousOn p (Icc u v)) (huv : u ≤ v) (hW : 0 < W) (hl : 0 ≤ l)
    (h1 : o+W*l = u) (h2 : o+W*1 = v) :
    Agree (tailLaw p) (densLaw (unitFun p u v o W)) o W l 1 := fun E hE => by
  have hA : Measurable fun x : ℝ => (x-o)/W := by fun_prop
  have hs : MeasurableSet (Ico (o+W*l) (o+W*1) ∩ (fun x => (x-o)/W) ⁻¹' E) :=
    measurableSet_Ico.inter (hA hE)
  have ht : MeasurableSet (Ico l 1 ∩ E) := measurableSet_Ico.inter hE
  have hc : Measurable fun x => ENNReal.ofReal (clamp p u v x) :=
    (clamp_cont hp huv).measurable.ennreal_ofReal
  have h3 : tailLaw p (Ico (o+W*l) (o+W*1) ∩ (fun x => (x-o)/W) ⁻¹' E) =
      ∫⁻ x in Ico (o+W*l) (o+W*1) ∩ (fun x => (x-o)/W) ⁻¹' E, ENNReal.ofReal (clamp p u v x) := by
    rw [tailLaw, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun x hx => ?_
    have h4 := hx.1
    rw [h1, h2] at h4
    simp only [clamp_eq (p := p) (Ico_subset_Icc_self h4)]
  rw [h3, ← lintegral_indicator hs, lintegral_affine o hW (hc.indicator hs),
    ← lintegral_const_mul _ (by
      exact (hc.indicator hs).comp (by fun_prop : Measurable fun y : ℝ => o+W*y)),
    densLaw, withDensity_apply _ ht,
    ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (a := (0:ℝ)) (b := 1)),
    Measure.restrict_restrict ht, inter_eq_left.mpr
      (show Ico l 1 ∩ E ⊆ Ico 0 1 from fun y hy => ⟨hl.trans hy.1.1, hy.1.2⟩),
    ← lintegral_indicator ht]
  refine lintegral_congr fun y => ?_
  have h4 : (o+W*y-o)/W = y := by field_simp; ring
  have h5 : o+W*y ∈ Ico (o+W*l) (o+W*1) ∩ (fun x => (x-o)/W) ⁻¹' E ↔ y ∈ Ico l 1 ∩ E := by
    rw [mem_inter_iff, mem_preimage, h4, mem_inter_iff]
    refine and_congr_left fun _ => ?_
    simp only [mem_Ico, add_le_add_iff_left, add_lt_add_iff_left, mul_le_mul_iff_right₀ hW,
      mul_lt_mul_iff_right₀ hW]
  by_cases hy : y ∈ Ico l 1 ∩ E
  · rw [indicator_of_mem (h5.mpr hy), indicator_of_mem hy, unitFun, ENNReal.ofReal_mul hW.le]
  · rw [indicator_of_notMem (fun h => hy (h5.mp h)), indicator_of_notMem hy, mul_zero]

/-- The slope of the new density inside the window and to its left. -/
theorem unitFun_deriv (huv : u ≤ v) (hW : 0 < W) (h1 : o+W*l = u) (h2 : o+W*1 = v) {y : ℝ}
    (hy : y < 1) (hyl : y ≠ l) :
    deriv (unitFun p u v o W) y = W^2 * bump p u v (o+W*y) := by
  have hc : ContinuousAt (fun y => o+W*y) y := by fun_prop
  rcases lt_or_gt_of_ne hyl with h | h
  · have h3 : o+W*y < u := by rw [← h1]; gcongr
    have h4 : unitFun p u v o W =ᶠ[𝓝 y] fun _ => W * p u := by
      filter_upwards [hc.eventually_lt continuousAt_const h3] with z hz
      rw [unitFun, clamp_left huv hz.le]
    rw [h4.deriv_eq, deriv_const, bump,
      indicator_of_notMem fun h5 : o+W*y ∈ Ioc u v => h3.not_gt h5.1, mul_zero]
  · have h3 : u < o+W*y := by rw [← h1]; gcongr
    have h3' : o+W*y < v := by rw [← h2]; gcongr
    have h4 : unitFun p u v o W =ᶠ[𝓝 y] fun y => W * p (o+W*y) := by
      filter_upwards [continuousAt_const.eventually_lt hc h3,
        hc.eventually_lt continuousAt_const h3'] with z hz hz'
      rw [unitFun, clamp_eq ⟨hz.le, hz'.le⟩]
    rw [h4.deriv_eq, deriv_copy, bump,
      indicator_of_mem (show o+W*y ∈ Ioc u v from ⟨h3, h3'.le⟩)]

/-- **The density of a window.** -/
theorem Setting.exists_unit (h : Setting D p) (hu : 0 < p u) (huv : u < v) :
    ∃ (φ : ℝ → ℝ) (o W l : ℝ), H1Density φ ∧ OracleCount.ext φ = φ ∧ 0 < W ∧ 0 ≤ l ∧ l < 1 ∧
      o+W*l = u ∧ o+W*1 = v ∧ (∀ y ∈ Icc 0 l, φ y = φ l) ∧ (∀ y ∈ Icc l 1, φ y = W * p (o+W*y)) ∧
      Agree (tailLaw p) (densLaw φ) o W l 1 ∧
      ∫ y in (0:ℝ)..1, (φ y * |deriv φ y|)^(2/3:ℝ) = W * ∫ x in u..v, rate p x := by
  have huD := h.pos u hu
  have hp := h.cont huD huv.le
  set q := ∫ x in u..v, p x with hq
  have hq1 : q ≤ 1 := by
    rw [hq, intervalIntegral.integral_of_le huv.le, ← h.density.total]
    exact setIntegral_le_integral h.density.integrable (Eventually.of_forall h.density.nonneg)
  set x₀ := (1-q)/p u with hx₀
  have hx0 : 0 ≤ x₀ := div_nonneg (by linarith) hu.le
  set W := v-u+x₀ with hWd
  have hW : 0 < W := by linarith
  set o := u-x₀ with ho
  have h1 : o+W*(x₀/W) = u := by rw [mul_div_cancel₀ _ hW.ne']; ring
  have h2 : o+W*1 = v := by rw [ho, hWd]; ring
  have hl : 0 ≤ x₀/W := by positivity
  have hl1 : x₀/W < 1 := by rw [div_lt_one hW]; linarith
  have hc : Continuous (clamp p u v) := clamp_cont hp huv.le
  have hφ : OracleCount.ext (unitFun p u v o W) = unitFun p u v o W := funext fun y => by
    rw [OracleCount.ext, unitFun, unitFun]
    rcases le_total y 0 with hy | hy
    · have h3 : W*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hW.le hy
      rw [min_eq_left (hy.trans zero_le_one), max_eq_left hy, clamp_left huv.le (by linarith),
        clamp_left huv.le (by linarith)]
    rcases le_total y 1 with hy1 | hy1
    · rw [min_eq_left hy1, max_eq_right hy]
    · have h3 : v ≤ o+W*y := by rw [← h2]; gcongr
      rw [min_eq_right hy1, max_eq_right zero_le_one, h2, clamp, clamp, min_self, min_eq_right h3]
  have hmem {y : ℝ} (hy : y ∈ Icc (x₀/W) 1) : o+W*y ∈ Icc u v := by
    constructor
    · rw [← h1]; gcongr; exact hy.1
    · rw [← h2]; gcongr; exact hy.2
  obtain ⟨b1, b2⟩ := h.bump_int huD huv.le
  refine ⟨unitFun p u v o W, o, W, x₀/W, ⟨?_, ?_, ?_, ?_⟩, hφ, hW, hl, hl1, h1, h2, ?_, ?_,
    unitFun_agree hp huv.le hW hl h1 h2, ?_⟩
  rotate_left 2
  · intro y _
    exact mul_nonneg hW.le (h.density.nonneg _)
  · simp only [unitFun]
    rw [intervalIntegral.integral_const_mul, copy_integral, h2, mul_zero, add_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable o u)
        (hc.intervalIntegrable u v)]
    have h3 : ∫ x in o..u, clamp p u v x = 1-q := by
      rw [intervalIntegral.integral_congr (g := fun _ => p u) fun x hx => ?_,
        intervalIntegral.integral_const, smul_eq_mul, ho, hx₀, sub_sub_cancel,
        div_mul_cancel₀ _ hu.ne']
      rw [uIcc_of_le (by linarith)] at hx
      exact clamp_left huv.le hx.2
    have h4 : ∫ x in u..v, clamp p u v x = q :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le huv.le] at hx; exact clamp_eq hx
    rw [h3, h4]; ring
  · intro y hy
    have h3 : o+W*y ≤ u := by rw [← h1]; gcongr; exact hy.2
    rw [unitFun, unitFun, h1, clamp_left huv.le h3, clamp_left huv.le le_rfl]
  · intro y hy
    rw [unitFun, clamp_eq (hmem hy)]
  · have hae : ∀ᵐ y : ℝ, y ∈ uIoc 0 1 → (unitFun p u v o W y *
        |deriv (unitFun p u v o W) y|)^(2/3:ℝ) =
          W * (W * (Ioc u v).indicator (rate p) (o+W*y)) := by
      filter_upwards [Measure.ae_ne volume (x₀/W), Measure.ae_ne volume (1:ℝ)] with y h3 h4 hy
      rw [uIoc_of_le zero_le_one] at hy
      rw [unitFun_deriv huv.le hW h1 h2 (lt_of_le_of_ne hy.2 h4) h3, unitFun]
      by_cases hin : o+W*y ∈ Ioc u v
      · rw [bump, indicator_of_mem hin, indicator_of_mem hin, clamp_eq (Ioc_subset_Icc_self hin),
          abs_mul, abs_of_pos (by positivity : 0 < W^2), rate,
          show W * p (o+W*y) * (W^2 * |deriv p (o+W*y)|) =
            W^3 * (p (o+W*y) * |deriv p (o+W*y)|) by ring,
          Real.mul_rpow (by positivity) (mul_nonneg (h.density.nonneg _) (abs_nonneg _)),
          ← Real.rpow_natCast W 3, ← Real.rpow_mul hW.le]
        norm_num
        ring
      · rw [bump, indicator_of_notMem hin, indicator_of_notMem hin]
        norm_num
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, copy_integral o ((Ioc u v).indicator (rate p)), h2,
      mul_zero, add_zero]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith : o ≤ v),
      setIntegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le huv.le]
    congr 2
    exact inter_eq_right.mpr (Ioc_subset_Ioc_left (by linarith))
  all_goals
    have key := h1_iff (f := unitFun p u v o W) |>.mpr ⟨fun y => W^2 * bump p u v (o+W*y),
      ((copy_integrable o hW b1).const_mul _).intervalIntegrable, by
        refine (((copy_integrable o hW b2).const_mul (W^4)).congr
          (Eventually.of_forall fun y => ?_)).intervalIntegrable
        ring, fun y hy => by
        have h3 : o ≤ o+W*y := by linarith [mul_nonneg hW.le hy.1]
        have h4 : o+W*y ≤ v := by rw [← h2]; gcongr; exact hy.2
        rw [intervalIntegral.integral_const_mul, pow_two, mul_assoc, copy_integral, mul_zero,
          add_zero, unitFun, unitFun, mul_zero, add_zero,
          h.clamp_ftc huD huv.le (by linarith) h3 h4, clamp_left huv.le (by linarith)]
        ring⟩
  · exact key.1
  · exact key.2

end OracleCount.LineThreshold
