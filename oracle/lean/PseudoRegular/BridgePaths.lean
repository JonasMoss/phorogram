module

public import PseudoRegular.ChainRobust
public import PseudoRegular.BridgeLowerHit
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real
local notation "I" => unitInterval
local notation "Path" => C(unitInterval, ℝ)
variable {k M : ℕ}


def pinnedPaths (a b : ChainRow k → ℝ) (x : ChainPaths k) : ChainPaths k :=
  fun i => ⟨fun u => x i u + (1-u.val)*a i + u.val*b i, by fun_prop⟩

def bridgePaths (a b : ChainRow k → ℝ) (x : ChainPaths k) : ChainPaths k :=
  pinnedPaths a b (fun i => unitBridge (x i))

theorem bridgePaths_apply (a b : ChainRow k → ℝ) (x : ChainPaths k) (i : ChainRow k) (u : I) :
    bridgePaths a b x i u = bridgeLevel (a i) (b i) (x i) u := rfl

theorem pinnedPaths_continuous :
    Continuous (fun p : ((ChainRow k → ℝ) × (ChainRow k → ℝ)) × ChainPaths k =>
      pinnedPaths p.1.1 p.1.2 p.2) := by
  refine continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [pinnedPaths,ContinuousMap.coe_mk]
  fun_prop

theorem bridgePaths_meas (a b : ChainRow k → ℝ) : Measurable (bridgePaths a b) :=
  Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    (bridgeLevel_meas _ _ u).comp (measurable_pi_apply i)

end OracleCount.PseudoRegular
