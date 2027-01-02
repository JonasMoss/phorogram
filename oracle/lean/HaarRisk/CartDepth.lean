module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Bounds on the cost of pruning a fully recursive middle-half tree,
without distributional assumptions or independence between generations.
Prices here exclude the common noise of the root. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Depth

/-- Nodes can be addresses in the grown tree. Record only their bias,
the split noise and the two child nodes. -/
structure Growth (α : Type*) where
  bias : α → ℝ
  noise : α → ℝ
  left : α → α
  right : α → α
  nonneg : ∀ i, 0 ≤ bias i
  shrink : ∀ i, bias (left i) + bias (right i) ≤ 7/16 * bias i

theorem shrink_of_middle {p b : ℝ} (hb : 0 ≤ b) (hl : 1/4 ≤ p) (hr : p ≤ 3/4) :
    p^3*b + (1-p)^3*b ≤ 7/16*b := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hb

variable {α : Type*} (G : Growth α)

/-- Exact cost of any finite pruning of the given tree. -/
inductive Pays : α → ℝ → Prop
  | stop (i) : Pays i (G.bias i)
  | split (i) {x y} (l : Pays (G.left i) x) (r : Pays (G.right i) y) :
      Pays i (G.noise i ^ 2 + x + y)

/-- Set all costs at the frontier to zero. -/
def lower : ℕ → α → ℝ
  | 0, _ => 0
  | n+1, i => min (G.bias i)
      (G.noise i ^ 2 + lower n (G.left i) + lower n (G.right i))

theorem lower_le_bias (n : ℕ) (i : α) : lower G n i ≤ G.bias i := by
  cases n with
  | zero => exact G.nonneg _
  | succ => exact min_le_left _ _

theorem any_pruning {i : α} {c : ℝ} (h : Pays G i c) (n : ℕ) :
    lower G n i ≤ c := by
  induction h generalizing n with
  | stop i => exact lower_le_bias G n i
  | split i _ _ hl hr =>
    cases n with
    | zero =>
      have := hl 0
      have := hr 0
      simp only [lower] at *
      nlinarith [sq_nonneg (G.noise i)]
    | succ n =>
      exact (min_le_right _ _).trans (add_le_add (add_le_add le_rfl (hl n)) (hr n))

theorem attainable (n : ℕ) (i : α) :
    ∃ c, Pays G i c ∧ c ≤ lower G n i + (7/16)^n * G.bias i := by
  induction n generalizing i with
  | zero => exact ⟨_, .stop i, by simp [lower]⟩
  | succ n ih =>
    rw [lower]
    rcases le_total (G.bias i)
        (G.noise i ^ 2 + lower G n (G.left i) + lower G n (G.right i)) with h|h
    · rw [min_eq_left h]
      exact ⟨_, .stop i, le_add_of_nonneg_right (mul_nonneg (by positivity) (G.nonneg i))⟩
    rw [min_eq_right h]
    obtain ⟨x, hx, bx⟩ := ih (G.left i)
    obtain ⟨y, hy, by'⟩ := ih (G.right i)
    refine ⟨_, .split i hx hy, ?_⟩
    have hh := mul_le_mul_of_nonneg_left (G.shrink i)
      (by positivity : (0:ℝ) ≤ (7/16)^n)
    rw [pow_succ (7/16:ℝ) n]
    linarith

end OracleCount.Cart.Depth
