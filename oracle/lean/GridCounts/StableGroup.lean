module
public import GridCounts.StableSlideReturnCount
public import GridCounts.StableSlidePairLimit
import Mathlib.Tactic

/-! # Groups of rival knots between two returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count by the incoming bin i. The last interior knot is y (k+1). Both the single-knot case and an arbitrary number of tiny intermediate bins are allowed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def groupAlt (W : ℝ → ℝ) (D b B ρ C H s : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => ∃ k : ℕ, i ≤ k ∧ k+2 ≤ m ∧
    b ≤ y (i+1)-y i ∧ y (k+1)-y (i+1) ≤ B ∧
    y (i+1)-y i + 3*D/4 ≤ y (k+2)-y (k+1) ∧ D ≤ y (k+2)-y (k+1) ∧
    (∀ n ≤ j, x n ∉ Set.Ioo (y (i+1)-b) (y (i+1)+ρ)) ∧
    ∃ a f c d, returnPair W H s x j y m a f c d ∧ c ≤ i ∧ k+2 ≤ d ∧
      d-c ≤ M ∧ x (f+1)-x a ≤ C*D

def groupAim (D h L : ℝ) (v : ℕ → (ℝ → ℝ) → ℤ)
    (w : Path × Path) (y : ℕ → ℝ) (i k : ℕ) : Prop :=
  let b := slideIndex h (y (i+1))*h
  let a := v (slideIndex h (y (i+1))) (outsideTrace b (b+L) w)
  |slideDir D a| * √L ≤ 1 ∧ edgeSlope (linePath w) (y (k+1)) (y (k+2)) ∈ slideBand D a

def groupTest (D h L : ℝ) (v : ℕ → (ℝ → ℝ) → ℤ) (w : Path × Path)
    (H s : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => ∃ k : ℕ, i ≤ k ∧ k+2 ≤ m ∧
    3*h ≤ y (i+1)-y i ∧ y (k+1)-y (i+1) ≤ L/4 ∧
    y (i+1)-y i + 3*D/4 ≤ y (k+2)-y (k+1) ∧ D ≤ y (k+2)-y (k+1) ∧
    groupAim D h L v w y i k ∧ slideClear h L (y (i+1)) x j ∧
    ∃ a f c d, returnPair (linePath w) H s x j y m a f c d ∧ c ≤ i ∧ k+2 ≤ d ∧ d-c ≤ M

end OracleCount.GridCone
