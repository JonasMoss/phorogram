import NoLog.Price
import NoLog.Square
import SampleTree.Density.Defs

/-! # The rule without a logarithm

Dyadic intervals are words, as in `SampleTree.Defs`. Let N be the number of observations in I, and D the number in its left
half minus the number in its right half. The rule keeps the Haar coefficient of I if D² ≥ t N, with the price
t = 192 (1 + log⁺(N / (n^(4/3) |I|²))). It looks at the intervals with |I| > 1/n² and has no other parameter. The note is
`oracle/explore/addresses.md`, section 5. -/

noncomputable section
namespace NoLog
open SampleTree Survey

variable {n : ℕ}

/-- The number of observations in I. -/
def number (X : Sample n) (I : Node) : ℕ := count X (start I, start I + len I)

/-- The number in the left half minus the number in the right half. -/
def diff (X : Sample n) (I : Node) : ℝ := (number X (I ++ [false]) : ℝ) - number X (I ++ [true])

/-- The coefficient of I is kept. Here `price θ N` is 192 (1 + log⁺(N/θ)). -/
def Keep (X : Sample n) (I : Node) : Prop :=
  price ((n:ℝ)^(4/3:ℝ) * len I ^ 2) (number X I) * number X I ≤ diff X I ^ 2

open Classical in
/-- **The estimator.** It is 1 plus the kept Haar terms of the empirical law, for the intervals with |I| > 1/n². The
function `wave I` is 1 on the left half of I, -1 on the right half, and 0 elsewhere. -/
def noLog (X : Sample n) (x : ℝ) : ℝ :=
  1 + ∑ I ∈ words (Nat.clog 2 (n^2)), if Keep X I then diff X I / (n * len I) * wave I x else 0

end NoLog
