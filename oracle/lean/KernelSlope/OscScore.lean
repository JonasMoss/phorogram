module

public import KernelSlope.Risk
import Mathlib.Tactic

/-! # The second derivative contribution of one observation

For oracle/notes/ratio-one-general.md, §1, (1.1). Differentiating
the reflected kernel twice in x leaves a cosine series in t, the
observation. The coefficients still decay faster than every power.
-/

noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

def bendScore (b x t : ℝ) :=
  cosSum (fun k => -((Real.pi*k)^2 * (weight b k * cosB k x))) t

theorem bendScore_fast {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Fast (fun k => -((Real.pi*k)^2 * (weight b k * cosB k x))) :=
  (fast_weight (a := fun k => cosB k x) hb (fun k => cosB_abs k x)).shift 2

theorem bendScore_cont {b : ℝ} (hb : 0 < b) (x : ℝ) : Continuous (bendScore b x) :=
  (bendScore_fast hb x).cos_cont

end OracleCount.KernelSlope
