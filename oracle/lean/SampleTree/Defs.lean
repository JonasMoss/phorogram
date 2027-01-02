import Mathlib

/-! # White noise on the dyadic tree: the model, the risk and the cost of a tree

The proofs for `Survey.sample_tree`. The note is `oracle/explore/sample-and-tree.md`. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SampleTree

/-- A dyadic interval in [0,1], as the word of left (`false`) and right (`true`) turns that leads to it. The empty word is
[0,1]. The interval J is contained in I exactly when the word of I is a prefix of the word of J. -/
abbrev Node := List Bool

/-- One number for each dyadic interval. -/
abbrev Coeff := Node → ℝ

/-- Independent standard normal variables, one for each dyadic interval. -/
def noise : Measure Coeff := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure noise := by unfold noise; infer_instance

/-- The risk at b of the estimator m, which sees y = b + σ z: the mean of ∑ (m(y)_I - b_I)². -/
def risk (σ : ℝ) (m : Coeff → Coeff) (b : Coeff) : ℝ≥0∞ :=
  ∫⁻ z, ∑' I, ENNReal.ofReal ((m (fun J => b J + σ * z J) I - b I)^2) ∂noise

/-- The minimax risk over Θ: the least worst risk of a measurable estimator. -/
def minimaxRisk (σ : ℝ) (Θ : Set Coeff) : ℝ≥0∞ :=
  ⨅ (m : Coeff → Coeff) (_ : Measurable m), ⨆ b ∈ Θ, risk σ m b

/-- A tree: a finite set that has with I every dyadic interval that contains I. The empty set is a tree. -/
def IsTree (T : Finset Node) : Prop := ∀ I ∈ T, ∀ J, J <+: I → J ∈ T

/-- The cost of the best tree: the least ∑_{I ∉ T} b_I² + σ² |T| over all trees T. -/
def treeCost (σ : ℝ) (b : Coeff) : ℝ≥0∞ :=
  ⨅ (T : Finset Node) (_ : IsTree T), (∑' I, if I ∈ T then 0 else ENNReal.ofReal (b I ^ 2)) + ENNReal.ofReal (σ^2) * T.card

/-- Swap the two halves of I, with everything below them: after the word I, the next turn is reversed. All other words
stay. -/
def swapHalves : Node → Node → Node
  | [], [] => []
  | [], c :: J => (!c) :: J
  | _ :: _, [] => []
  | a :: I, c :: J => if a = c then c :: swapHalves I J else c :: J

/-- The two conditions on the class: with b it has every b' with |b'| ≤ |b|, and every result of swapping the halves of a
dyadic interval. -/
structure Closed (Θ : Set Coeff) : Prop where
  shrink : ∀ b ∈ Θ, ∀ b' : Coeff, (∀ I, |b' I| ≤ |b I|) → b' ∈ Θ
  swap : ∀ b ∈ Θ, ∀ I, (fun J => b (swapHalves I J)) ∈ Θ

end SampleTree
