module
public import Penalised.EdgeRepair
public import Penalised.EdgeBias
public import Penalised.EdgeCompare
import Mathlib.Tactic

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

def edgeEnergy (f : ℝ → ℝ) (a b : ℝ) :=
  ∫ t in a..b, ((Ioc (0:ℝ) 1).indicator (deriv f) t)^2

def edgeLoss {n : ℕ} (f : ℝ → ℝ) (a b r : ℝ) (X : Fin n → ℝ) (B : Bins) :=
  r * ∫ t in a..b, (f t - histogram X B t)^2

def edgeMean (f : ℝ → ℝ) (w : ℕ → ℝ) (p δ a b : ℝ) (n : ℕ) :=
  ∫ X, edgeLoss f a b ((n:ℝ)^(2/3:ℝ)) X (estimator n (w n) p δ X) ∂iidLaw (densLaw f) n

end OracleCount.Penalised
