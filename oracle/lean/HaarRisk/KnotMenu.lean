module

public import HaarRisk.KnotBase
import Mathlib.Tactic

/-! Menus of orthogonal contrasts, used in knot-stein.md. -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot

/-- Coordinates absent from every option can be discarded. -/
structure Menu (ι : Type) where
  sets : Finset (Finset ι)
  ne : sets.Nonempty
  cover : ∀ i : ι, ∃ S ∈ sets, i ∈ S
  μ : ι → ℝ
  price : Finset ι → ℝ

namespace Menu

variable {ι : Type} (M : Menu ι)

def score (z : ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ i ∈ S, (M.μ i + z i)^2) - M.price S

def Wins (z : ι → ℝ) (S : Finset ι) : Prop :=
  S ∈ M.sets ∧ ∀ T ∈ M.sets, M.score z T ≤ M.score z S

/-- Base includes the mean noise of the always fitted root. -/
def loss (base : ℝ) (z : ι → ℝ) (S : Finset ι) : ℝ :=
  base + ∑ i ∈ S, (z i ^ 2 - M.μ i ^ 2)

def fixed (base : ℝ) (S : Finset ι) : ℝ :=
  base + ∑ i ∈ S, (1 - M.μ i ^ 2)

end Menu
end OracleCount.Knot
