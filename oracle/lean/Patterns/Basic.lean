module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Ordered split patterns and the sum of a cost over their leaves

The definitions here also serve the finite menu comparisons, without requiring
the embedding into the empirical binary tree library.
-/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.Patterns

/-- Cut into k ≥ 2 pieces of positive relative lengths. -/
structure Pattern where
  k : ℕ
  p : Fin k → ℝ
  two : 2 ≤ k
  pos : ∀ j, 0 < p j
  sum : ∑ j, p j = 1

namespace Pattern
variable (π : Pattern) {l r : ℝ}

/-- Total length of the first i pieces. -/
def cut (i : ℕ) : ℝ := ∑ j : Fin π.k with j.val < i, π.p j

/-- Right end of piece number i in the interval from l to r. -/
def knot (l r : ℝ) (i : ℕ) : ℝ := l + π.cut i * (r-l)

theorem cut_zero : π.cut 0 = 0 := by simp [cut]

theorem cut_top : π.cut π.k = 1 := by simp [cut,π.sum]

theorem cut_succ (j : Fin π.k) : π.cut (j+1) = π.cut j + π.p j := by
  have h : (Finset.univ.filter fun i : Fin π.k => i.val < j.val+1) =
      insert j (Finset.univ.filter fun i : Fin π.k => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [cut,h,Finset.sum_insert (by simp),cut,add_comm]

theorem cut_mono : Monotone π.cut := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ hi => lt_of_lt_of_le hi h) fun j _ _ => (π.pos j).le

theorem cut_nonneg (i : ℕ) : 0 ≤ π.cut i := π.cut_zero.symm.trans_le (π.cut_mono i.zero_le)

theorem cut_le {i : ℕ} (h : i ≤ π.k) : π.cut i ≤ 1 := (π.cut_mono h).trans_eq π.cut_top

theorem cut_lt (j : Fin π.k) : π.cut j < π.cut (j+1) := by
  rw [π.cut_succ]
  exact lt_add_of_pos_right _ (π.pos j)

theorem knot_zero : π.knot l r 0 = l := by simp [knot,π.cut_zero]

theorem knot_top : π.knot l r π.k = r := by simp [knot,π.cut_top]

theorem knot_diff (j : Fin π.k) : π.knot l r (j+1) - π.knot l r j = π.p j*(r-l) := by
  rw [knot,knot,π.cut_succ]
  ring

theorem knot_lt (h : l < r) (j : Fin π.k) : π.knot l r j < π.knot l r (j+1) := by
  rw [← sub_pos,π.knot_diff]
  exact mul_pos (π.pos j) (sub_pos.mpr h)

theorem le_knot (h : l ≤ r) (i : ℕ) : l ≤ π.knot l r i :=
  le_add_of_nonneg_right (mul_nonneg (π.cut_nonneg i) (sub_nonneg.mpr h))

theorem knot_le (h : l ≤ r) {i : ℕ} (hi : i ≤ π.k) : π.knot l r i ≤ r := by
  have := mul_le_mul_of_nonneg_right (π.cut_le hi) (sub_nonneg.mpr h)
  unfold knot
  linarith

theorem kpos : 0 < π.k := lt_of_lt_of_le two_pos π.two

/-- Another piece next to the given one. -/
theorem other (j : Fin π.k) : ∃ i : Fin π.k, i ≠ j ∧ π.p i + π.p j ≤ 1 := by
  have : Nontrivial (Fin π.k) := Fin.nontrivial_iff_two_le.mpr π.two
  obtain ⟨i,hi⟩ := exists_ne j
  refine ⟨i,hi,?_⟩
  rw [← π.sum,← Finset.sum_pair hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (π.pos j).le

theorem p_lt (j : Fin π.k) : π.p j < 1 := by
  obtain ⟨i,_,h⟩ := π.other j
  linarith [π.pos i]

theorem telescope (F : ℝ → ℝ) (l r : ℝ) :
    ∑ j : Fin π.k, (F (π.knot l r (j+1)) - F (π.knot l r j)) = F r - F l := by
  rw [Fin.sum_univ_eq_sum_range (fun j => F (π.knot l r (j+1)) - F (π.knot l r j)),
    Finset.sum_range_sub (fun j => F (π.knot l r j)),π.knot_top,π.knot_zero]

/-- A superadditive function of intervals does not grow when the interval is cut. -/
theorem sum_le (h : l < r) (A : ℝ → ℝ → ℝ)
    (hA : ∀ x t y, l ≤ x → x < t → t < y → y ≤ r → A x t + A t y ≤ A x y) :
    ∑ j : Fin π.k, A (π.knot l r j) (π.knot l r (j+1)) ≤ A l r := by
  have aux (n : ℕ) (hn : n < π.k) : ∑ j ∈ Finset.range (n+1),
      A (π.knot l r j) (π.knot l r (j+1)) ≤ A l (π.knot l r (n+1)) := by
    induction n with
    | zero => simp [π.knot_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : l < π.knot l r (n+1) := (π.le_knot h.le n).trans_lt (π.knot_lt h ⟨n,by omega⟩)
      exact (add_le_add_left (ih (by omega)) _).trans
        (hA _ _ _ le_rfl h1 (π.knot_lt h ⟨n+1,hn⟩) (π.knot_le h.le hn))
  have := aux (π.k-1) (by have := π.two; omega)
  rwa [Nat.sub_add_cancel π.kpos,π.knot_top,← Fin.sum_univ_eq_sum_range
    (fun j => A (π.knot l r j) (π.knot l r (j+1)))] at this

end Pattern

variable {ι : Type*}

inductive PTree (S : ι → Pattern) where
  | leaf
  | node (i : ι) (c : Fin (S i).k → PTree S)

namespace PTree
variable {S : ι → Pattern}

instance : Nonempty (PTree S) := ⟨.leaf⟩

/-- Sum of d over the bins of the tree on the interval from l to r. -/
def fold (d : ℝ → ℝ → ℝ) : PTree S → ℝ → ℝ → ℝ
  | .leaf, l, r => d l r
  | .node i c, l, r => ∑ j, (c j).fold d ((S i).knot l r j) ((S i).knot l r (j+1))

end PTree
end OracleCount.Patterns
