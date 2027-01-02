module
public import HistogramAIC.LikelihoodMesh
import Mathlib.Tactic

/-! Histogram paths with fixed artificial endpoints.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment

variable {n k : ℕ} {X : Sample n} {l r s : ℝ}
  {ok ok' : ℝ → ℝ → Prop} {F : ℝ → ℝ → ℝ}

structure Bin (X : Sample n) (l r : ℝ) : Prop where
  width : 1/(n:ℝ) ≤ r-l
  occ : ∃ i, X i ∈ Ioc l r

theorem Bin.lt (e : Bin X l r) : l < r := by
  obtain ⟨_,h⟩ := e.occ
  exact h.1.trans_le h.2

def cap (X : Sample n) (K : ℕ) (l r : ℝ) := binCount X l r ≤ K

theorem count_add (X : Sample n) {l u r : ℝ} (a : l ≤ u) (b : u ≤ r) :
    binCount X l r = binCount X l u + binCount X u r := by
  unfold binCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mem_Ioc]
  split_ifs <;> first | rfl | exfalso; grind

inductive Seg (X : Sample n) (ok : ℝ → ℝ → Prop) (F : ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℕ → ℝ → Prop
  | single {l r : ℝ} (e : Bin X l r) (h : ok l r) : Seg X ok F l r 1 (F l r)
  | cons {l u r : ℝ} {k : ℕ} {s : ℝ} (e : Bin X l u) (h : ok l u)
      (cut : ∃ i, X i = u) (tail : Seg X ok F u r k s) :
      Seg X ok F l r (k+1) (F l u+s)

theorem Seg.lt (p : Seg X ok F l r k s) : l < r := by
  induction p with
  | single e _ => exact e.lt
  | cons e _ _ _ ih => exact e.lt.trans ih

theorem Seg.pos (p : Seg X ok F l r k s) : 0 < k := by cases p <;> omega

theorem Seg.mono (p : Seg X ok F l r k s) (h : ∀ a b, ok a b → ok' a b) :
    Seg X ok' F l r k s := by
  induction p with
  | single e g => exact .single e (h _ _ g)
  | cons e g c _ ih => exact .cons e (h _ _ g) c ih

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment
