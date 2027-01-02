module
public import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Crossing edges at a fixed spatial resolution

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Only edges with four separated endpoints are counted.
Interleaved edges use a cutoff on the split radius of the
omitted endpoint measured against the first path.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped Classical

/-- The heights of [a,c] and [b,d] switch order, allowing equality
at the two ends of their overlap. -/
def interleavedCross (W : ℝ → ℝ) (s a b c d : ℝ) : Prop :=
  s ≤ b-a ∧ s ≤ c-b ∧ s ≤ d-c ∧
    0 ≤ (W b - splitChord W b a c)*(W c - splitChord W c b d)

/-- The heights of [a,d] and [b,c] switch order on [b,c]. -/
def nestedCross (W : ℝ → ℝ) (s a b c d : ℝ) : Prop :=
  s ≤ b-a ∧ s ≤ c-b ∧ s ≤ d-c ∧
    (W b - splitChord W b a d)*(W c - splitChord W c a d) ≤ 0

/-- The edge [a,b] belongs to the reference path. -/
def crossesEdge (W : ℝ → ℝ) (s D a b u v : ℝ) : Prop :=
  (interleavedCross W s a u b v ∧ splitRadius u a b ≤ D) ∨
  (interleavedCross W s u a v b ∧ splitRadius v a b ≤ D) ∨
  nestedCross W s a u v b ∨ nestedCross W s u a b v

/-- All edges of y meeting the crossing test for at least one edge of x. -/
def crossBins (W : ℝ → ℝ) (s D : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    Finset ℕ :=
  (Finset.range m).filter fun i => ∃ t < j, crossesEdge W s D (x t) (x (t+1)) (y i) (y (i+1))

theorem mem_crossBins {W : ℝ → ℝ} {s D : ℝ} {x y : ℕ → ℝ} {j m i : ℕ} :
    i ∈ crossBins W s D x j y m ↔
      i < m ∧ ∃ t < j, crossesEdge W s D (x t) (x (t+1)) (y i) (y (i+1)) := by
  simp only [crossBins,Finset.mem_filter,Finset.mem_range]

end OracleCount.GridCone
