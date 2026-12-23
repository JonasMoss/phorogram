module

public import PhiFinite.LevelDefs

/-! # Definitions for the rounding

Stage 8 of `oracle/notes/phi-law-finite.md`, sections 9.2 and 9.3. `cost`, `meanCost` and `kink` are
in `PhiFinite.LevelDefs`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The sum of f i p j over the interior knots p of P with neighbours i and j. -/
def knotSum (P : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  open scoped Classical in
  ∑ x ∈ (P ×ˢ P ×ˢ P).filter fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2, f x.1 x.2.1 x.2.2

/-- A good knot: bins of length at least ρ, λ and both slopes at most Y, σ ≤ |κ| ≤ U. -/
def GoodKnot (δ ρ σ U Y : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : Prop :=
  ρ ≤ δ * ((p:ℝ) - i) ∧ ρ ≤ δ * ((j:ℝ) - p) ∧ δ * ((j:ℝ) - i) ≤ Y ∧
    |MeshExcess.slope g i p| ≤ Y * √δ ∧ |MeshExcess.slope g p j| ≤ Y * √δ ∧
    σ ≤ |kink δ g i p j| ∧ |kink δ g i p j| ≤ U

/-- The two main terms of the price of moving p one step to the left. -/
def moveMain (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  √δ * |kink δ g i p j| * |g (p-1)| +
    δ * g (p-1)^2 * (1 / (δ * ((p:ℝ) - i)) + 1 / (δ * ((j:ℝ) - p)))

/-- The error terms: δ times the length, the cubes and the squares of the two bins. -/
def moveRest (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  δ * (δ * ((j:ℝ) - i) + (δ * ((j:ℝ) - i))^3 +
    (MeshExcess.slope g i p)^2 * ((p:ℝ) - i) + (MeshExcess.slope g p j)^2 * ((j:ℝ) - p))

end OracleCount.PhiFinite
