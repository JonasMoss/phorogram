import SampleTree.Defs
import Survey.Basic

/-! # Samples of a density and dyadic trees: the class, the risk and the cost of a tree

The definitions for `Survey.sample_tree_density`. The note is `oracle/explore/sample-and-tree-densities.md`. Dyadic
intervals are words, as in `SampleTree.Defs`. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SampleTree

/-- The left end of a dyadic interval. The word starts with the turn at [0,1). -/
def start : Node → ℝ
  | [] => 0
  | c :: I => ((if c then 1 else 0) + start I) / 2

/-- The length of a dyadic interval. -/
def len (I : Node) : ℝ := (1/2)^I.length

/-- The Haar coefficient of f at I: the integral over the left half minus the one over the right half, divided by √|I|. -/
def haar (f : ℝ → ℝ) (I : Node) : ℝ :=
  ((∫ x in start I..start I + len I / 2, f x) - ∫ x in start I + len I / 2..start I + len I, f x) / Real.sqrt (len I)

/-- The mean of f over I. -/
def height (f : ℝ → ℝ) (I : Node) : ℝ := (∫ x in start I..start I + len I, f x) / len I

/-- Exchange the two halves of the interval I = [l, l + |I|). All other points stay. -/
def swapAt (I : Node) (x : ℝ) : ℝ :=
  if start I ≤ x ∧ x < start I + len I / 2 then x + len I / 2
  else if start I + len I / 2 ≤ x ∧ x < start I + len I then x - len I / 2 else x

/-- f is a probability density on [0,1] with 0 ≤ f ≤ M. Values outside [0,1] do not matter for the sample or the loss. -/
structure DensityLE (M : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ M
  mass : ∫ x in (0:ℝ)..1, f x = 1

/-- The two conditions on the class. (i) With f it has every density f' between 1/2 and 3/2 whose Haar coefficients are at
most those of f in size. (ii) With f it has every f with the halves of one dyadic interval exchanged. -/
structure ClosedClass (Θ : Set (ℝ → ℝ)) : Prop where
  shrink : ∀ f ∈ Θ, ∀ f', DensityLE (3/2) f' → (∀ x, 1/2 ≤ f' x) → (∀ I, |haar f' I| ≤ |haar f I|) → f' ∈ Θ
  swap : ∀ f ∈ Θ, ∀ I, f ∘ swapAt I ∈ Θ

/-- The mean loss ∫ (est - f)² at f, for n observations. An estimator is a function of the sample and the place. -/
def sampleRisk {n : ℕ} (est : Survey.Sample n → ℝ → ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((est X x - f x)^2)) ∂Survey.samples f n

/-- The minimax risk over Θ from n observations: the least worst risk of a measurable estimator. -/
def sampleMinimax (n : ℕ) (Θ : Set (ℝ → ℝ)) : ℝ≥0∞ :=
  ⨅ (est : Survey.Sample n → ℝ → ℝ) (_ : Measurable (Function.uncurry est)), ⨆ f ∈ Θ, sampleRisk est f

/-- The cost A(f) of the best tree if each node costs 1/n: the least ∑_{I ∉ T} b_I² + |T| / n over all trees T. Here b_I
are the Haar coefficients of f. This is the cost for white noise with σ² = 1/n. -/
def flatCost (n : ℕ) (f : ℝ → ℝ) : ℝ≥0∞ := treeCost (Real.sqrt (1/n)) (haar f)

/-- The cost of the best tree if the node I costs the mean of f over I, divided by n. -/
def heightCost (n : ℕ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (T : Finset Node) (_ : IsTree T), (∑' I, if I ∈ T then 0 else ENNReal.ofReal (haar f I ^ 2)) +
    ∑ I ∈ T, ENNReal.ofReal (height f I / n)

end SampleTree
