module

public import FixedBin.Rates

/-! Least widths for the degree-six example, as in the “Setting” of
oracle/note/fixed-bin/README.md. The sequence need not be monotone. -/
open Filter Topology Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

structure Widths (w : ℕ → ℝ) : Prop where
  feasible : ∀ n, 1 ≤ n → 0 < w n ∧ w n ≤ 1/2
  vanishes : Tendsto w atTop (𝓝 0)
  slow : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ) * w n) atTop atTop

def FitsOn {n : ℕ} (w : ℝ) (T : Data n → ℝ) : Prop :=
  Measurable T ∧ ∀ X, T X ∈ Icc w (1-w) ∧
    ∀ t ∈ Icc w (1-w), empirical X t ≤ empirical X (T X) + 1 / (n : ℝ)

structure FitsWidths (w : ℕ → ℝ) (T : Sequence) : Prop where
  measurable : ∀ n, Measurable (T n)
  fits : ∀ n, 1 ≤ n → FitsOn (w n) (T n)

end OracleCount.FixedBin
