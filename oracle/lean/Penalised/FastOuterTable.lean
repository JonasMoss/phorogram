module
public import Penalised.FastOuterFrame
public import Penalised.FastOuterSkip
import Mathlib.Tactic

/-! The conditional table of physical competitors. The no-cut score
may be replaced by a measurable version. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterTable
open Real Set OuterFrame ShapeInterface ScanWinShift
open OracleCount.Penalised.Local

variable {n : ℕ} {X Y : Fin n → ℝ} {D F : Bins}
  {w y h τ ρ α z v σ a L ξ s A B t u l r d η δ ε : ℝ}

def row (X : Fin n → ℝ) (y h α z v σ a L A B : ℝ) (F : Bins) :=
  ScanObserved.anchor X α z v σ y h A B a L (outside α z v X (y+h*A) (y+h*B) F)

def mk (X : Fin n → ℝ) (w y h τ ρ α z v σ a L ξ s : ℝ) : Table :=
  ⟨τ,ξ,a*√L,s,{e | ∃ A B F, Allowed w y h τ ρ A B F ∧ row X y h α z v σ a L A B F = e}⟩

def full (X : Fin n → ℝ) (w y h τ ρ α z v σ a L ξ : ℝ) :=
  mk X w y h τ ρ α z v σ a L ξ (OuterSkip.best w y (y+h*τ) α z v X)

/-- Uniform approximation only for the empty insertion. The marked
comparison in an interior core is a separate test. -/
def Uniform (X : Fin n → ℝ) (w y h τ ρ α z v σ a L ξ ε : ℝ) (W : Path) : Prop :=
  ∀ A B F, Allowed w y h τ ρ A B F → ∀ t ∈ Icc 0 τ,
    |outside α z v X (y+h*A) (y+h*B) F +
      ShapeSwap.value α z v X (y+h*A) (y+h*B) (y+h*t) (y+h*t) -
      value (full X w y h τ ρ α z v σ a L ξ) W t (row X y h α z v σ a L A B F)| ≤ ε

end OracleCount.Penalised.Extreme.Fast.OuterTable
