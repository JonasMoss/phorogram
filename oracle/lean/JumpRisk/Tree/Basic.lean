module

public import JumpRisk.Interface

/-! # Binary trees and functions given piece by piece

A tree cuts an interval (a, a+w] into halves again and again. `pw φ T a w` is the function equal
to φ on each piece. `Good f T a w e`: some lines on the pieces are within e of f in squared L².
`sum_leaves_le`: there are few trees with a given number of leaves. The weights z^leaves have a
sum of at most 2z, for every bound on the depth, if z ≤ 1/4. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk

/-- A finite tree of cuts into halves. -/
inductive Tree
  | leaf : Tree
  | node : Tree → Tree → Tree

namespace Tree

/-- The number of pieces. -/
def leaves : Tree → ℕ
  | leaf => 1
  | node l r => leaves l + leaves r

theorem leaves_pos : ∀ T : Tree, 1 ≤ T.leaves
  | leaf => le_rfl
  | node l _ => (leaves_pos l).trans (Nat.le_add_right _ _)

open Classical in
/-- The trees of depth at most d. -/
def upTo : ℕ → Finset Tree
  | 0 => {leaf}
  | d+1 => insert leaf ((upTo d ×ˢ upTo d).image fun p => node p.1 p.2)

theorem leaf_mem (d : ℕ) : leaf ∈ upTo d := by cases d <;> simp [upTo]

theorem node_mem {l r : Tree} {d : ℕ} (hl : l ∈ upTo d) (hr : r ∈ upTo d) :
    node l r ∈ upTo (d+1) := by simp [upTo, hl, hr]

theorem mem_upTo : ∀ (T : Tree) (d : ℕ), T.leaves ≤ d + 1 → T ∈ upTo d
  | leaf, d, _ => leaf_mem d
  | node l r, 0, h => by have := l.leaves_pos; have := r.leaves_pos; simp only [leaves] at h; omega
  | node l r, d+1, h => by
      have := l.leaves_pos
      have := r.leaves_pos
      simp only [leaves] at h
      exact node_mem (mem_upTo l d (by omega)) (mem_upTo r d (by omega))

/-- **Few trees.** This recursion replaces the Catalan numbers. -/
theorem sum_leaves_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1/4) (d : ℕ) :
    ∑ T ∈ upTo d, z ^ T.leaves ≤ 2 * z := by
  classical
  induction d with
  | zero => simp [upTo, leaves]; linarith
  | succ d ih =>
    have hs : 0 ≤ ∑ T ∈ upTo d, z ^ T.leaves := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ∑ T ∈ (upTo d ×ˢ upTo d).image (fun p => node p.1 p.2), z ^ T.leaves ≤
        (∑ T ∈ upTo d, z ^ T.leaves) ^ 2 := by
      refine (Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans_eq ?_
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      simp only [leaves, pow_add]
    have h3 : leaf ∉ (upTo d ×ˢ upTo d).image fun p => node p.1 p.2 := by simp
    rw [upTo, Finset.sum_insert h3, leaves, pow_one]
    nlinarith

end Tree

/-- The function equal to φ a w on each piece (a, a+w] of the tree. -/
def pw (φ : ℝ → ℝ → ℝ → ℝ) : Tree → ℝ → ℝ → ℝ → ℝ
  | .leaf, a, w, x => φ a w x
  | .node l r, a, w, x => if x ≤ a + w/2 then pw φ l a (w/2) x else pw φ r (a + w/2) (w/2) x

/-- Some lines on the pieces have squared distance at most e to f. -/
def Good (f : ℝ → ℝ) : Tree → ℝ → ℝ → ℝ → Prop
  | .leaf, a, w, e => ∃ c s, ∫ x in a..(a+w), (c + s * (x - (a + w/2)) - f x) ^ 2 ≤ e
  | .node l r, a, w, e =>
      ∃ e₁ e₂, e₁ + e₂ ≤ e ∧ Good f l a (w/2) e₁ ∧ Good f r (a + w/2) (w/2) e₂

theorem Good.mono {f : ℝ → ℝ} : ∀ {T : Tree} {a w e e' : ℝ}, Good f T a w e → e ≤ e' →
    Good f T a w e'
  | .leaf, _, _, _, _, ⟨c, s, h⟩, he => ⟨c, s, h.trans he⟩
  | .node _ _, _, _, _, _, ⟨e₁, e₂, h, h1, h2⟩, he => ⟨e₁, e₂, h.trans he, h1, h2⟩

theorem Good.nonneg {f : ℝ → ℝ} : ∀ {T : Tree} {a w e : ℝ}, Good f T a w e → 0 ≤ w → 0 ≤ e
  | .leaf, _, _, _, ⟨_, _, h⟩, hw => le_trans (intervalIntegral.integral_nonneg
      (le_add_of_nonneg_right hw) fun _ _ => sq_nonneg _) h
  | .node _ _, _, _, _, ⟨_, _, h, h1, h2⟩, hw =>
      have hw' := div_nonneg hw two_pos.le
      (add_nonneg (h1.nonneg hw') (h2.nonneg hw')).trans h

end OracleCount.JumpRisk
