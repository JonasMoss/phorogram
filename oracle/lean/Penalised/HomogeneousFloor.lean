module
public import Penalised.Homogeneous
public import SharpRisk.Main
public import SharpRisk.Positive
import Mathlib.Tactic

/-! The least loss K for slope one is at least the constant C of the best histogram for the sample.
So K is positive and the lower bound for the best width and price is not empty. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised
open SharpRisk GeneralPilot

/-- The rule from the sample cannot beat the best histogram for the sample. -/
theorem miseConstant_ge_sharp {f : ℝ → ℝ} (hf : H1Density f) {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ miseConstant f c p := by
  have hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (c * (n:ℝ)^(-(1/3):ℝ))) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := Nat.cast_pos.mpr hn
    rw [mul_left_comm, ← Real.rpow_add this]; norm_num
  have hw0 : Tendsto (fun n : ℕ => c * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop).const_mul c
  refine le_of_tendsto_of_tendsto (oracle_tendsto hf)
    (estimator_mise_limit (δ := 1) hf hc hp one_pos hw) ?_
  obtain ⟨M, -, hM⟩ := estimator_rate (δ := 1) hf hc hp one_pos hw
  filter_upwards [hM, hw0.eventually_le_const one_pos, eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
  have hi : Integrable (fun X => histLoss f X (estimator n (c * (n:ℝ)^(-(1/3):ℝ)) p 1 X))
      (iidLaw (densLaw f) n) := by
    have h := h1.1.const_mul ((n:ℝ)^(2/3:ℝ))⁻¹
    refine h.congr (ae_of_all _ fun X => ?_)
    simp only [scaledLoss]
    rw [inv_mul_cancel_left₀ hs.ne']
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun X => oracleLoss_nonneg f X) hi (ae_of_all _ fun X => ?_)) hs.le
  exact oracleLoss_le f X ((estimator_spec n (by positivity) h2 hp one_pos).2 X).1.1

theorem square_integral_pos :
    0 < ∫ x in (0:ℝ)..1, ((3*x^2) * |deriv (fun x : ℝ => 3*x^2) x|)^(2/3:ℝ) := by
  have hd (x : ℝ) : deriv (fun x : ℝ => 3*x^2) x = 6*x := by
    have : HasDerivAt (fun x : ℝ => 3*x^2) (6*x) x := by
      convert (hasDerivAt_pow 2 x).const_mul 3 using 1; norm_num; ring
    exact this.deriv
  simp_rw [hd]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) one_pos
  · refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.rpow_const (by fun_prop) fun _ => .inr (by norm_num)
  · have := hx.1; positivity

/-- K is at least the constant C of the oracle. -/
theorem sharp_le_bestUnitRisk : sharpC ≤ bestUnitRisk := by
  have h := le_ciInf fun z : {z : ℝ × ℝ // 0 < z.1 ∧ 0 ≤ z.2} =>
    miseConstant_ge_sharp square_h1 z.2.1 z.2.2
  exact le_of_mul_le_mul_right (h.trans_eq square_best) square_integral_pos

theorem bestUnitRisk_pos : 0 < bestUnitRisk := sharpC_pos.trans_le sharp_le_bestUnitRisk

end OracleCount.Penalised
