module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Countable

/-!
# Chains of stationary bins for the intensity `lam / x`: definitions and the goal

See section 2 of `oracle/notes/contents-lean.md`.
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Profile

/-- `H² - 2 H ḡ` for a bin `[a,b)` with `c` observations: `H = c / (b - a)`, and `ḡ` is the mean of
`lam / x` over the bin. -/
def level (lam : ℝ) (c : ℕ) (a b : ℝ) : ℝ :=
  (c / (b - a)) ^ 2 - 2 * (c / (b - a)) * (lam * Real.log (b / a) / (b - a))

/-- The energy at the right end: minus the derivative of the cost of the bin in `b`. -/
def energyR (lam : ℝ) (c : ℕ) (a b : ℝ) : ℝ := level lam c a b + 2 * (c / (b - a)) * (lam / b)

/-- The energy at the left end: the derivative of the cost of the bin in `a`. -/
def energyL (lam : ℝ) (c : ℕ) (a b : ℝ) : ℝ := level lam c a b + 2 * (c / (b - a)) * (lam / a)

/-- Bins with the counts `cs`, listed **from right to left**, fill `[a,b)`. The energy at `b` is `E`,
and it is the same on both sides of each inner knot. -/
def Chain (lam : ℝ) : List ℕ → ℝ → ℝ → ℝ → Prop
  | [], a, b, _ => a = b
  | c :: cs, a, b, E => ∃ t, 0 < t ∧ t < b ∧ energyR lam c t b = E ∧
      Chain lam cs a t (energyL lam c t b)

/-- **Chains with different counts.** They have the same ends and the same last energy for
countably many ratios of the ends only. -/
def ChainGoal : Prop := ∀ lam : ℝ, 0 < lam → ∀ cs cs' : List ℕ, (∀ c ∈ cs, 1 ≤ c) →
  (∀ c ∈ cs', 1 ≤ c) → cs ≠ cs' →
    {q : ℝ | ∃ b E, 0 < b ∧ Chain lam cs (q * b) b E ∧ Chain lam cs' (q * b) b E}.Countable

end TameBins.Profile
