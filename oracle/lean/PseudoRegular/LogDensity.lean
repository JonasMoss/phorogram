module

public import PseudoRegular.LogSlope
public import Information.Positive
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

variable {f : ℝ → ℝ}

def runWeight (f : ℝ → ℝ) (x : ℝ) := (f x * |deriv f x|)^(2/3:ℝ)
def smallWeight (f : ℝ → ℝ) (x : ℝ) := f x * runWeight f x
def smallB (f : ℝ → ℝ) := ∫ x, smallWeight f x ∂unitVol

theorem runWeight_int (h : H1Density f) : Integrable (runWeight f) unitVol :=
  (Information.riskDensity_integrable h).1

theorem smallWeight_int (h : H1Density f) : Integrable (smallWeight f) unitVol := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  refine ((runWeight_int h).const_mul M).mono' ((Budget.dens_ae h).mul
    (runWeight_int h).aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx' := Ioc_subset_Icc_self hx
  have hf := h.nonneg x hx'
  have hw : 0 ≤ runWeight f x := by unfold runWeight; positivity
  rw [Real.norm_of_nonneg (show 0 ≤ smallWeight f x from mul_nonneg hf hw)]
  exact mul_le_mul_of_nonneg_right ((ext_eq hx').symm.trans_le (hM ⟨x,hx',rfl⟩)) hw

theorem smallB_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    0 < smallB f := by
  have hp : 0 ≤ᵐ[unitVol] smallWeight f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hf := h.nonneg x (Ioc_subset_Icc_self hx)
    change 0 ≤ smallWeight f x
    unfold smallWeight runWeight
    positivity
  refine (integral_nonneg_of_ae hp).lt_of_ne fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp (smallWeight_int h)).mp he.symm
  have hj := Information.J_pos h hne
  rw [run_unit_integral] at hj
  refine hj.ne (integral_eq_zero_of_ae ?_).symm
  filter_upwards [hz] with x hx
  change f x * runWeight f x = 0 at hx
  rcases mul_eq_zero.mp hx with hf|hw
  · simp [hf,Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num)]
  · exact hw

theorem log_point (hp : LargePrice) {b w : ℝ} (hb : 0 ≤ b) (hz : b = 0 → w = 0) :
    LogGap (fun t => w * priceU (t/b)) (w * regularK) (binRate/2*(b*w)) := by
  rcases hb.eq_or_lt with he|he
  · simp [LogGap,hz he.symm]
  have hh := (LogGap.dilate hp (inv_pos.mpr he)).mul_const w
  rw [div_inv_eq_mul,mul_assoc] at hh
  refine hh.congr fun t => ?_
  dsimp only
  rw [div_eq_mul_inv t b]
  ring

theorem weight_log_gap (hp : LargePrice) (h : H1Density f) :
    ∀ᵐ x ∂unitVol, LogGap (fun t => runD (ext f) (runSlope f) t x)
      (runWeight f x * regularK) (binRate/2*smallWeight f x) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp only [runD,runSlope,ext_eq (Ioc_subset_Icc_self hx),indicator_of_mem hx]
  refine log_point hp (h.nonneg x (Ioc_subset_Icc_self hx)) ?_
  intro hz
  simp [hz,Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num)]


/-- Monotonicity controls all positive density values with one price t/M. -/
theorem log_envelope (hp : LargePrice) (h : H1Density f) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in atTop, ∀ᵐ x ∂unitVol,
      0 ≤ t/log t*(runWeight f x * regularK - runD (ext f) (runSlope f) t x) ∧
      t/log t*(runWeight f x * regularK - runD (ext f) (runSlope f) t x) ≤ A * runWeight f x := by
  obtain ⟨F,hF⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  let M := max F 1
  have hm : 0 < M := one_pos.trans_le (le_max_right _ _)
  have hv := binRate_pos
  refine ⟨binRate/2/M⁻¹+1,by positivity,?_⟩
  filter_upwards [(LogGap.dilate hp (inv_pos.mpr hm)).eventually_lt_const (lt_add_one _),
    eventually_gt_atTop 1] with t ht ht1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx' := Ioc_subset_Icc_self hx
  simp only [runD,runSlope,ext_eq hx',indicator_of_mem hx,runWeight]
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht1
  rcases (h.nonneg x hx').eq_or_lt with hz|hf
  · simp [← hz,Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num)]
  have hfx : f x ≤ M := (ext_eq hx').symm.trans_le ((hF ⟨x,hx',rfl⟩).trans (le_max_left _ _))
  have hle : t*M⁻¹ ≤ t/f x := by rw [← div_eq_mul_inv]; gcongr
  have h0 := priceU_le_regularK (div_nonneg ht0.le hf.le)
  have h1 := priceU_mono (show 0 ≤ t*M⁻¹ by positivity) (div_nonneg ht0.le hf.le) hle
  rw [← mul_sub, mul_left_comm, mul_comm (binRate/2/M⁻¹+1)]
  exact ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr h0)),
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h1)
      (show 0 ≤ t/log t by positivity)).trans ht.le) (by positivity)⟩

theorem runG_log_gap (hp : LargePrice) (h : H1Density f) :
    LogGap (runG f) (limitingC f) (binRate/2*smallB f) := by
  obtain ⟨A,ha,he⟩ := log_envelope hp h
  let V := fun t x => t/log t*(runWeight f x * regularK - runD (ext f) (runSlope f) t x)
  have hi (t : ℝ) (ht : 0 ≤ t) : Integrable (V t) unitVol :=
    (((runWeight_int h).mul_const regularK).sub (runD_integrable h.dens ht)).const_mul _
  have hh : Tendsto (fun t => ∫ x, V t x ∂unitVol) atTop
      (𝓝 (∫ x, binRate/2*smallWeight f x ∂unitVol)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => A*runWeight f x)
      ((eventually_ge_atTop 0).mono fun t ht => (hi t ht).aestronglyMeasurable) ?_
      ((runWeight_int h).const_mul A) (weight_log_gap hp h)
    filter_upwards [he] with t ht
    filter_upwards [ht] with x hx
    exact (Real.norm_of_nonneg hx.1).trans_le hx.2
  rw [integral_const_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  unfold V limitingC
  rw [integral_const_mul,integral_sub ((runWeight_int h).mul_const _) (runD_integrable h.dens ht),
    integral_mul_const,runG_unit,run_unit_integral,mul_comm regularK]
  rfl

end OracleCount.PseudoRegular
