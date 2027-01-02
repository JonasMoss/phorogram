module
public import HaarRisk.CartDepth
import Mathlib.Tactic

/-! Local lower charges in a grown middle-half tree. A charge can use
a fixed number of generations below its node, independently of the
depth from the root. Costs exclude the common root noise. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Depth

variable {α : Type*} (G : Growth α)

/-- Optimum with a forced stop d levels below this node. -/
def upper : ℕ → α → ℝ
  | 0, i => G.bias i
  | d+1, i => min (G.bias i)
      (G.noise i ^ 2 + upper d (G.left i) + upper d (G.right i))

theorem upper_nonneg (d : ℕ) (i : α) : 0 ≤ upper G d i := by
  induction d generalizing i with
  | zero => exact G.nonneg i
  | succ d ih =>
    exact le_min (G.nonneg i) (add_nonneg (add_nonneg (sq_nonneg _) (ih _)) (ih _))

theorem upper_le_bias (d : ℕ) (i : α) : upper G d i ≤ G.bias i := by
  cases d with
  | zero => exact le_rfl
  | succ => exact min_le_left _ _

theorem upper_step (d : ℕ) (i : α) : upper G (d+1) i ≤ upper G d i := by
  induction d generalizing i with
  | zero => exact upper_le_bias G 1 i
  | succ d ih =>
    exact min_le_min (le_refl (G.bias i)) (add_le_add
      (add_le_add (le_refl (G.noise i ^ 2)) (ih (G.left i))) (ih (G.right i)))

/-- The split noise capped at the bias left after reserving enough
for both child subtrees. For d = 1 the reserves use the child stumps. -/
def charge (d : ℕ) (i : α) : ℝ :=
  min (G.noise i ^ 2) (G.bias i - upper G d (G.left i) - upper G d (G.right i))

theorem charge_nonneg (d : ℕ) (i : α) : 0 ≤ charge G d i := by
  apply le_min (sq_nonneg _)
  linarith [G.shrink i, G.nonneg i, upper_le_bias G d (G.left i),
    upper_le_bias G d (G.right i)]

theorem charge_step (d : ℕ) (i : α) : charge G d i ≤ charge G (d+1) i :=
  min_le_min le_rfl (by linarith [upper_step G d (G.left i), upper_step G d (G.right i)])

def accumulated (q : α → ℝ) : ℕ → α → ℝ
  | 0, _ => 0
  | n+1, i => q i + accumulated q n (G.left i) + accumulated q n (G.right i)

/-- The charges may be reduced independently, in particular to zero
outside a prescribed length band. Sum over the entire grown tree
through n levels, even below nodes at which the oracle stops. -/
theorem accumulated_bounds (d : ℕ) {q : α → ℝ} (hq : ∀ i, q i ≤ charge G d i)
    (n : ℕ) (i : α) :
    accumulated G q n i ≤ upper G d i ∧ accumulated G q n i ≤ lower G n i := by
  induction n generalizing i with
  | zero => exact ⟨upper_nonneg G d i, le_rfl⟩
  | succ n ih =>
    obtain ⟨hl, hl'⟩ := ih (G.left i)
    obtain ⟨hr, hr'⟩ := ih (G.right i)
    have hnoise := (hq i).trans (min_le_left _ _)
    have hb := (hq i).trans (min_le_right _ _)
    rw [accumulated, lower]
    constructor
    · apply le_trans _ (upper_step G d i)
      rw [upper]
      exact le_min (by linarith) (add_le_add (add_le_add hnoise hl) hr)
    · exact le_min (by linarith) (add_le_add (add_le_add hnoise hl') hr')

theorem local_lower (d : ℕ) {keep : α → Prop} [DecidablePred keep]
    {i : α} {c : ℝ} (hc : Pays G i c) (n : ℕ) :
    accumulated G (fun j => if keep j then charge G d j else 0) n i ≤ c := by
  have hq (j : α) : (if keep j then charge G d j else 0) ≤ charge G d j := by
    split
    · exact le_rfl
    · exact charge_nonneg G d j
  exact (accumulated_bounds G d hq n i).2.trans (any_pruning G hc n)

end OracleCount.Cart.Depth
