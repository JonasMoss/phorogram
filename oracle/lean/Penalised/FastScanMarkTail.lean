module
public import Penalised.FastScanMinimum
public import Penalised.FastScanReflection
import Mathlib.Tactic

/-! A uniform Gaussian tail for the two endpoint heights above the
minimum of a unit Wiener segment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMarkTail
open MeasureTheory ProbabilityTheory Set Real ScanRebuild ScanMinimum ScanReflection
open OracleCount.Penalised.Local
open scoped NNReal

def size (p : Mark) := max |p.2.1| |p.1 - p.2.1|

theorem size_meas : Measurable size := by unfold size; fun_prop

theorem size_bound (y : ℝ) (hy : 0 ≤ y) :
    (marks 1 0).real {p | y < size p} ≤ 4 * exp (-(1/8)*y^2) := by
  let B := fun x : ℝ≥0 => fun W : Path => W (0+x.val) - W 0
  have hb : IsPreBrownianReal B wiener := wiener_brownian.toIsPreBrownianReal.shift 0
  have hm (x) : StronglyMeasurable (B x) :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).stronglyMeasurable
  have hc (W : Path) : Continuous (B · W) := by unfold B; fun_prop
  obtain ⟨hi,hp⟩ := strip_moment (hb.isFilteredPreBrownianReal_natural hm)
    hc (fun W => by simp [B]) (T := 1) zero_lt_one (y/4)
  let E := {W | exp (y^2/4) ≤ exp (strip B 1 (y/4) W)}
  have hE : wiener.real E ≤ 4 * exp (-(1/8)*y^2) := by
    apply le_of_mul_le_mul_left _ (exp_pos (y^2/4))
    refine (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hi _).trans (hp.trans_eq ?_)
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  refine le_trans ?_ hE
  unfold Measure.real
  rw [← (data_law zero_lt_one).map_eq,
    Measure.map_apply (data_meas _) (measurableSet_lt measurable_const size_meas)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W h0 h
  have hz : W 0 = 0 := h0
  obtain ⟨z,hz'⟩ := ScanArgmin.times_nonempty zero_lt_one (ScanExtend.restrict 1 W)
  obtain ⟨hz',hmin⟩ := (ScanArgmin.times_iff W).mp hz'
  change y < max |ScanArgmin.level (ScanExtend.restrict 1 W)|
    |W 1 - ScanArgmin.level (ScanExtend.restrict 1 W)| at h
  rw [ScanArgmin.level_eq W hz' hmin] at h
  have hinc (x t : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
      y < W t - W x → W ∈ E := by
    have he := strip_controls hc (x := ⟨x,hx.1⟩) (y := ⟨t,ht.1⟩)
      (T := 1) hx.2 ht.2 W
    simp only [B,zero_add,sub_sub_sub_cancel_right] at he
    intro hs
    apply exp_le_exp.mpr
    simp only [strip,NNReal.coe_one,Real.sqrt_one,div_one,B,zero_add]
    nlinarith [mul_le_mul_of_nonneg_left (hs.le.trans he) hy]
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hone : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  rcases lt_max_iff.mp h with h|h
  · rcases lt_abs.mp h with h|h
    · exact hinc 0 z hzero hz' (by simpa [hz] using h)
    · exact hinc z 0 hz' hzero (by linarith)
  rcases lt_abs.mp h with h|h
  · exact hinc z 1 hz' hone h
  · exact hinc 1 z hone hz' (by linarith)

theorem tail : ∃ C : ℝ, 0 < C ∧ ∃ k : ℝ, 0 < k ∧ ∀ y : ℝ, 1 ≤ y →
    (marks 1 0).real {p | y < size p} ≤ C * exp (-k*y^2) :=
  ⟨4,by norm_num,1/8,by norm_num,fun y hy => size_bound y (zero_le_one.trans hy)⟩

end OracleCount.Penalised.Extreme.Fast.ScanMarkTail
