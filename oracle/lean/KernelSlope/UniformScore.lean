module

public import KernelSlope.Risk
import Mathlib.Tactic

/-! # The slope contribution of one observation

For oracle/notes/ratio-one-general.md, §1. At a fixed location x the
observation t enters the slope through a cosine series in t.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

def slopeScore (b x t : ℝ) := slopeSum (fun k => weight b k * cosB k t) x

def scoreCoef (b x : ℝ) (k : ℕ) := -(Real.pi * k * (weight b k * sinB k x))

theorem slopeScore_eq (b x : ℝ) : slopeScore b x = cosSum (scoreCoef b x) := by
  funext t
  refine tsum_congr fun k => ?_
  unfold scoreCoef
  ring

theorem scoreCoef_fast {b : ℝ} (hb : 0 < b) (x : ℝ) : Fast (scoreCoef b x) := by
  unfold scoreCoef
  simpa only [pow_one] using
    (fast_weight (a := fun k => sinB k x) hb (fun k => sinB_abs k _)).shift 1

theorem slopeScore_cont {b : ℝ} (hb : 0 < b) (x : ℝ) : Continuous (slopeScore b x) := by
  rw [slopeScore_eq]
  exact (scoreCoef_fast hb x).cos_cont

end OracleCount.KernelSlope
