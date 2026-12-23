module

public import MeshExcess.UpperCost
public import MeshExcess.LowerWalk

/-! # Definitions for the limit on fine meshes

See `oracle/notes/phi-law-finite.md`, stages 1 to 4 of section 10. Lengths are counted in cells of
width δ. The path of the note is W(kδ) = √δ · psum g k, and its slopes and kinks are
`slope g i j / √δ`. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The walk with drift μ. -/
def drift (μ : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ := μ * k + psum g k

/-- The point k is a point of increase up to a, for n steps on both sides. -/
def IncAt (μ a : ℝ) (n : ℕ) (g : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 n, drift μ g (k - i) ≤ drift μ g k + a ∧ drift μ g k - a ≤ drift μ g (k + i)

/-- The flag χ of the note. An odd point also looks at the second step to its left. -/
def flagF (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  open scoped Classical in
  if (1 ≤ k ∧ 8 < |g (k-1)|) ∨ (Odd k ∧ 2 ≤ k ∧ 8 < |g (k-2)|) then 1 else 0

/-- The cost F_* of one bin, with a site cost b at its right end. -/
def finCost (δ e : ℝ) (b : ℕ → ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  baseCost (δ * √δ) g i j + e / ((j:ℝ) - i) +
    √e * (δ * √δ) * ((j:ℝ) - i) * (flagF g i + flagF g j) + b j

/-- Site costs: nonnegative, and zero at the coarse points. -/
def Site (b : ℕ → ℝ) : Prop := (∀ k, 0 ≤ b k) ∧ ∀ k, Even k → b k = 0

/-- Site costs that forbid the points of S for chains from 0 to M: one such point costs more than
the chain without interior knots. They depend on the path. -/
def wall (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  open scoped Classical in if k ∈ S then 1 + finCost δ e 0 g 0 M else 0

/-- The points of the optimal chain from 0 to m, with both ends. Ties: the least predecessor. -/
def pts (c : ℕ → ℕ → ℝ) (m : ℕ) : Finset ℕ :=
  if _h : 0 < m then insert m (pts c (prev c m)) else {0}
termination_by m
decreasing_by exact prev_lt c ‹_›

/-- What the insertion of q saves in the bin (i, j) of the path h, without penalty and tax. -/
def saving (δ : ℝ) (h : ℕ → ℝ) (i q j : ℕ) : ℝ :=
  let F := fun x y : ℕ => (δ * ((y:ℝ) - x))^3 / 12 + (h y - h x)^2 / (δ * ((y:ℝ) - x))
  F i j - F i q - F q j

/-- i and j are neighbours in P. -/
def Next (P : Finset ℕ) (i j : ℕ) : Prop := i ∈ P ∧ j ∈ P ∧ i < j ∧ ∀ k ∈ P, k ≤ i ∨ j ≤ k

/-- p and q are the first and the last knot of an isolated cluster at threshold ρ, of size at most d,
with net kink at most σ. The outer bins exist, so a run that contains 0 or M is not isolated. -/
def FlatCluster (δ ρ d σ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (p q : ℕ) : Prop :=
  p ≤ q ∧ δ * ((q:ℝ) - p) ≤ d ∧
  (∀ a b, Next P a b → p ≤ a → b ≤ q → δ * ((b:ℝ) - a) < ρ) ∧
  ∃ i j, Next P i p ∧ Next P q j ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ ρ ≤ δ * ((j:ℝ) - q) ∧
    |slope g q j - slope g i p| ≤ σ * √δ

/-- The number of these clusters. -/
def flatCount (δ ρ d σ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) : ℕ :=
  open scoped Classical in
  ((P ×ˢ P).filter fun x => FlatCluster δ ρ d σ g P x.1 x.2).card

end OracleCount.PhiFinite
