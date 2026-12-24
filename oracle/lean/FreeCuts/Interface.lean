module

public import FreeCuts.Excess

/-!
# Definitions shared by the two halves of the notched density

`U` is the sample on the uniform scale, `U i = F (X i)`. See `oracle/notes/notched-density.md`.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ}

/-- Number of observations in the closed interval [a,b]. -/
def cnt (U : Fin n → ℝ) (a b : ℝ) : ℕ := (Finset.univ.filter fun i => U i ∈ Icc a b).card

/-- Number of observations in the open interval (a,b). -/
def cntIoo (U : Fin n → ℝ) (a b : ℝ) : ℕ := (Finset.univ.filter fun i => U i ∈ Ioo a b).card

/-- Free places in the interval (α,β) with `c` observations: the numbers `0 < j < c` such that
exactly `j` of these observations lie to the left of `α + (j/c)(β-α)`. -/
def meetings (U : Fin n → ℝ) (α β : ℝ) : ℕ :=
  ((Finset.Ioo 0 (cntIoo U α β)).filter fun j : ℕ =>
    cntIoo U α (α + (j : ℝ) / cntIoo U α β * (β - α)) = j).card

/-- The empirical law of `U` is close to the uniform law at `a`, on both sides, at all scales:
never more than 3/2 times the expected number, and a squared error of at most `τ s`. -/
def Good (τ : ℝ) (U : Fin n → ℝ) (a : ℝ) : Prop :=
  ∀ s, 0 < s →
    (a + s ≤ 1 → (cnt U a (a + s) : ℝ) ≤ 3 / 2 * n * s ∧
      ((cnt U a (a + s) : ℝ) / n - s) ^ 2 ≤ τ * s) ∧
    (0 ≤ a - s → (cnt U (a - s) a : ℝ) ≤ 3 / 2 * n * s ∧
      ((cnt U (a - s) a : ℝ) / n - s) ^ 2 ≤ τ * s)

/-- `n` independent uniform observations on [0,1]. -/
def unif (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => volume.restrict (Icc (0 : ℝ) 1)

end FreeCuts
