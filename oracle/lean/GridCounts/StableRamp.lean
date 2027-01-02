module
public import GridCounts.StableCellSlope
import Mathlib.Tactic

/-! # Tilting the sample over a time interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use a unit ramp between two cuts. The cost response of a path has linear and quadratic coefficients. Subtract the endpoint chord in the linear term so that it is uniformly bounded at an optimum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def ramp (a b v : ℝ) : ℝ := min b (max a v) - a

def rampTilt (W : ℝ → ℝ) (a b h v : ℝ) := W v + h*ramp a b v

def rampLin (W : ℝ → ℝ) (a b : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, (ramp a b (x (i+1))-ramp a b (x i))*edgeSlope W (x i) (x (i+1))

def rampQuad (a b : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, (ramp a b (x (i+1))-ramp a b (x i))^2/(x (i+1)-x i)

def rampScore (W : ℝ → ℝ) (r a b h : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  2*h*(rampLin W a b x j - (b-a)*edgeSlope W 0 r) + h^2*rampQuad a b x j

theorem ramp_step {a b p q : ℝ} (hpq : p ≤ q) :
    0 ≤ ramp a b q - ramp a b p ∧ ramp a b q - ramp a b p ≤ q-p := by
  unfold ramp
  constructor
  · grind
  · grind

end OracleCount.GridCone
