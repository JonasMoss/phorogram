module

public import PseudoRegular.PathSure
public import PseudoRegular.MergeGrid
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real SharpRisk PriceLimit SharpCount.Mesh
open scoped Topology
local notation "Path" => C(unitInterval, ℝ)
open AlmostSure

def startOffset (τ : ℝ) (W u : ℝ → ℝ) (k : ℕ) : ℝ :=
  (W (k*τ) - u (k*τ)) / √τ

def startTime (τ : ℝ) (K : ℕ) (W u : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, √τ * hat (startOffset τ W u k)

def scoreMean (X : ℝ → Path → ℝ) (x : ℝ) := ∫ w, X x w ∂unitBrownianLaw

/-- The deterministic information used to transfer a normalized
block score to a curve with a bounded integral of its squared slope. -/
def ScoreControl (X : ℝ → Path → ℝ) (A δ τ ε : ℝ) (K : ℕ)
    (W : ℝ → ℝ) (Y : ℕ → Path) (u : ℝ → ℝ) : Prop :=
  (∑ k ∈ Finset.range K, √τ * exp (-|startOffset τ W u k|)) ≤ A*(K*τ) ∧
  ∃ (G : Finset ℕ) (x : ℕ → ℝ), G ⊆ Finset.range K ∧
    ((Finset.range K \ G).card : ℝ) ≤ 5*(K*τ)/δ^2 ∧
    (∀ k ∈ G, |startOffset τ W u k - x k| ≤ 3*δ) ∧
    |∑ k ∈ G, √τ * (X (x k) (Y k) - scoreMean X (x k))| ≤ ε * (K*τ)

end OracleCount.PseudoRegular
