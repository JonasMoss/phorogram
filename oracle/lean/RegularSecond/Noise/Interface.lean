module

public import RegularSecond.Select.Interface

/-! # The noise part: definitions used inside this folder

The statements to prove are `NoiseFacts` of `Select/Interface`. Here the quadratic part is written
as one form in the centred counts with a banded matrix, which is $a_{|i-j|}$ except on the diagonal
in the first and last K bins. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

/-- The distance of two bins. -/
def lag (i j : ℕ) : ℕ := ((i:ℤ) - j).natAbs

/-- The coefficient of $\xi_i\xi_j$ in the quadratic part. -/
def coef (K : ℕ) (a : ℕ → ℝ) (m i j : ℕ) : ℝ :=
  if i = j then lagTotal K a - ∑ l ∈ Finset.Icc 1 K, a l *
    ((if i + l < m then 1 else 0) + if l ≤ i then 1 else 0) else a (lag i j)

/-- $\frac m{n^2}\sum_{i,j}c_{ij}x_ix_j$. -/
def bandForm (K : ℕ) (a : ℕ → ℝ) (n m : ℕ) (x : ℕ → ℝ) : ℝ :=
  m / n ^ 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, coef K a m i j * x i * x j

end OracleCount.RegularSecond.Noise
