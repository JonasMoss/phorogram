module
public import GridCounts.StableVisitLayoutWitness
import Mathlib.Tactic

/-! # Starts strictly inside the two extreme pairs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The core of a path in a shifted block consists of starts strictly
between the extreme starts of each path in the block.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

def visitStarts (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j i : ℕ) : Finset ℕ :=
  (range j).filter fun l => visitBlock b N r (x l) = i

def visitFirst (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j i : ℕ) : ℕ :=
  if h : (visitStarts b N r x j i).Nonempty then (visitStarts b N r x j i).min' h else 0

def visitLast (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j i : ℕ) : ℕ :=
  if h : (visitStarts b N r x j i).Nonempty then (visitStarts b N r x j i).max' h else 0

def visitOuter (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j i : ℕ) :=
  Set.Ioo (x (visitFirst b N r x j i)) (x (visitLast b N r x j i))

def visitCore (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) :=
  (visitStarts b N r x j i).filter fun n =>
    x n ∈ visitOuter b N r x j i ∩ visitOuter b N r y m i

def visitCoreBlocks (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ)
    (I : Finset ℕ) :=
  I.filter fun i => (visitCore b N r x j y m i).Nonempty ∧ (visitCore b N r y m x j i).Nonempty

def visitExtremes (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (I : Finset ℕ) :=
  I.image (fun i => x (visitFirst b N r x j i)) ∪ I.image (fun i => x (visitLast b N r x j i))

theorem visitStarts.bounds {n : ℕ} (hn : n ∈ visitStarts b N r x j i) :
    visitFirst b N r x j i ∈ visitStarts b N r x j i ∧
    visitLast b N r x j i ∈ visitStarts b N r x j i ∧
    visitFirst b N r x j i ≤ n ∧ n ≤ visitLast b N r x j i := by
  have h : (visitStarts b N r x j i).Nonempty := ⟨n,hn⟩
  rw [visitFirst,visitLast,dite_eq_left h,dite_eq_left h]
  exact ⟨min'_mem _ _,max'_mem _ _,min'_le _ _ hn,le_max' _ _ hn⟩

end OracleCount.GridCone
