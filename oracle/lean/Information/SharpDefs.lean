module

public import Information.Achieve
import Mathlib.Tactic

@[expose] public section

/-! # The functional in the sharp small-rate constant -/

open MeasureTheory
noncomputable section
namespace OracleCount.Information

/-- The integral J₁ of f^(5/3) |f'|^(2/3). The sharp gain at a small rate r is √(8/9 · K · J₁ · r),
where K is the classical constant. -/
def J1 (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, f x^(5/3:ℝ) * |deriv f x|^(2/3:ℝ)

end OracleCount.Information
