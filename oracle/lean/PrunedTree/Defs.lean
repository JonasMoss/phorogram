import ClassRisk.Basic

/-! # Dyadic trees: the definitions

For section 6 of `oracle/entries/roughness.md`. The pair (j,k) stands for the dyadic interval of level j with number k,
which is (k 2^(-j), (k+1) 2^(-j)]. A tree is the finite set of the intervals that are cut. This file has only what does
not depend on the sample. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.PrunedTree

/-- The dyadic interval of level j with number k. -/
def cell (i : ℕ × ℕ) : Set ℝ := Ioc ((i.2:ℝ) / 2^i.1) (((i.2:ℝ)+1) / 2^i.1)

/-- The mass of a dyadic interval. -/
def mass (f : ℝ → ℝ) (i : ℕ × ℕ) : ℝ := ∫ x in cell i, f x

/-- The Haar coefficient: the difference of the masses of the halves, over the root of the length. -/
def coef (f : ℝ → ℝ) (i : ℕ × ℕ) : ℝ := √(2^i.1) * (mass f (i.1+1, 2*i.2+1) - mass f (i.1+1, 2*i.2))

/-- The intervals that may be cut: they lie in [0,1] and have length at least n^(-2). -/
def Allowed (n : ℕ) (i : ℕ × ℕ) : Prop := i.2 < 2^i.1 ∧ 2^i.1 ≤ n^2

/-- A tree: intervals that may be cut, and with each interval the one of which it is a half. It can be empty. -/
def IsTree (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ i ∈ T, Allowed n i ∧ (i.1 ≠ 0 → (i.1-1, i.2/2) ∈ T)

/-- The price of a cut when f is known. -/
def price (f : ℝ → ℝ) (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  2^i.1 * (mass f i * Real.log n / n + Real.log n ^ 2 / n^2)

/-- The squared distance of f from its averages on the leaves of T. -/
def bias (f : ℝ → ℝ) (T : Finset (ℕ × ℕ)) : ℝ := (∫ x in (0:ℝ)..1, f x ^ 2) - 1 - ∑ i ∈ T, coef f i ^ 2

/-- What `pruned_bound` compares with: bias and price of a tree. -/
def cost (f : ℝ → ℝ) (n : ℕ) (T : Finset (ℕ × ℕ)) : ℝ := bias f T + ∑ i ∈ T, price f n i

end OracleCount.PrunedTree
