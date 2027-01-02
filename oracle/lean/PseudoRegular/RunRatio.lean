module

public import PseudoRegular.StageD
public import PseudoRegular.Critical
import Mathlib.Tactic

/-! Canonical integer caps and strict improvement over the subcritical limit. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

theorem critical_floor {l : ℝ} (hl : 0 < l) : CriticalRatio (fun n => ⌊l * scale n⌋₊) l := by
  simpa [CriticalRatio, Function.comp_def, mul_comm l] using
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hl.le).comp scale_limit

theorem critical_floor_pos {l : ℝ} (hl : 0 < l) :
    CriticalRatio (fun n => max 1 ⌊l * scale n⌋₊) l := by
  refine (critical_floor hl).congr' ?_
  filter_upwards [(critical_floor hl).pos hl] with n hn
  rw [max_eq_right (show 1 ≤ ⌊l * scale n⌋₊ from hn)]

theorem capG_strict {f : ℝ → ℝ} (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {l : ℝ} (hl : 0 < l) : capG f l < limitingC f := by
  have hr := critical_floor hl
  have ht := critical_mean h hl hr
  rw [← ht.limsup_eq]
  exact critical_limsup h hne (hr.liminf_eq.symm ▸ hl)

end OracleCount.PseudoRegular
