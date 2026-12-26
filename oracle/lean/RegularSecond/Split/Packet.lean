module
public import RegularSecond.Split.Defs

/-! # The two ingredients of a separating stage -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineFormula LineValues
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

/-- A smooth increment placed just to the right of c. -/
structure Piece (c ρ τ : ℝ) (r r' : ℝ → ℝ) : Prop where
  smooth : Smooth r r'
  mean : (∫ x, r x) = 0
  supp : ∃ p > (0:ℝ), ∀ x ∉ Icc (c+p) (c+ρ/2), r x = 0
  small : ∀ x, |r x| ≤ τ
  energy : ∫ x, r' x ^ 2 ≤ τ^2

def proj (r : ℝ → ℝ) (h a : ℝ) := (∫ x, r x ^ 2) - bias r h a

def offset (rev : Bool) : ℝ := if rev then 0 else 1/2

def band (N : ℕ) (κ h : ℝ) := |1/h - N| ≤ κ * N
def phase (z κ h : ℝ) := ∃ m : ℕ, |1/h - (m+z)| ≤ κ

structure Waves (rev : Bool) (N : ℕ) (D ε κ T : ℝ) (P : Curve) : Prop where
  top : ∀ h a, Win N h → P h a ≤ 12*D*LineValues.scale N
  high : 7*D*LineValues.scale N ≤ P (1/((N:ℝ)+offset rev)) 0
  low : ∀ h a, Win N h → T ≤ |1/h - N| → P h a ≤ 6*D*LineValues.scale N
  cancel : ∀ h, Win N h → band N κ h → phase (offset (!rev)) κ h →
    |P h 0 - 4*D*LineValues.scale N| ≤ ε*LineValues.scale N

def WaveLemma := ∀ (rev : Bool) (ρ τ D ε : ℝ), 0 < ρ → ρ ≤ 1/8 → 0 < τ → 0 < D → 0 < ε →
  ∃ κ > (0:ℝ), ∃ T > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∃ r r' s s' : ℝ → ℝ,
    Piece 2 ρ τ r r' ∧ Piece 3 ρ τ s s' ∧
    Waves rev N D ε κ T (fun h a => proj r h a + proj s h a)

end OracleCount.RegularSecond.Split
