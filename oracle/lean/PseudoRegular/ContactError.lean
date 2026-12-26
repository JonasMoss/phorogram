module

public import PseudoRegular.EnvScore
public import PseudoRegular.ThinMean
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}

def contactError (r : Bool) (N A δ τ ε : ℝ) : ℝ :=
  1000*A*(ε+thinGamma r*δ+1/√N)+1000*(1+thinEnvCap N+thinGamma r)*√τ/δ^2

end OracleCount.PseudoRegular
