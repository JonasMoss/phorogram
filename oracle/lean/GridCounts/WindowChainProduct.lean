module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A weighted sum over all labelled chains

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Start at a fixed
first bin. A step records both the level and the new state, so m steps
describe m+1 bins. The sum is over all choices, with no independence
or normalization assumption on the transition matrices.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α : Type*} {m s : ℕ}

/-- Chain of transitions with each level in [0,s]. -/
abbrev LevelChain (α : Type*) (s m : ℕ) := Fin m → Fin (s+1) × α

def chainLevel (v : LevelChain α s m) := ∑ i, (v i).1.val

def chainState (a : α) (v : LevelChain α s m) : Fin (m+1) → α :=
  Fin.cons a (fun i => (v i).2)

def chainProduct (P : ℕ → α → α → ℝ) (a : α) (v : LevelChain α s m) : ℝ :=
  ∏ i : Fin m, P (v i).1.val (chainState a v i.castSucc) (v i).2

private theorem chainState_succ (a : α) (e : Fin (s+1) × α) (v : LevelChain α s m)
    (i : Fin (m+1)) :
    chainState a (Fin.cons e v) i.succ = chainState e.2 v i := by
  cases i using Fin.cases <;> simp [chainState]

private theorem chainProduct_cons (P : ℕ → α → α → ℝ) (a : α) (e : Fin (s+1) × α)
    (v : LevelChain α s m) :
    chainProduct P a (Fin.cons e v) = P e.1.val a e.2 * chainProduct P e.2 v := by
  rw [chainProduct,Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.castSucc_succ,chainState_succ,Fin.cons_succ]
  simp [chainState,chainProduct]

variable [Fintype α]

/-- A weighted row bound for all allowed labels together iterates with
only one weight at the terminal state. -/
theorem chainProduct_sum {P : ℕ → α → α → ℝ} {W : α → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hP : ∀ k a b, 0 ≤ P k a b)
    (hrow : ∀ a, ∑ e : Fin (s+1) × α, P e.1.val a e.2 * W e.2 ≤ r * W a)
    (a : α) (m : ℕ) :
    ∑ v : LevelChain α s m, chainProduct P a v * W (chainState a v (Fin.last m)) ≤
      r^m * W a := by
  induction m generalizing a with
  | zero => simp [chainProduct,chainState,LevelChain]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin (s+1) × α)),
      Fintype.sum_prod_type]
    refine le_trans ?_ (show r^m * (∑ e : Fin (s+1) × α, P e.1.val a e.2 * W e.2) ≤
      r^(m+1) * W a from ?_)
    · rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      change ∑ v : LevelChain α s m, chainProduct P a (Fin.cons e v) *
        W (chainState a (Fin.cons e v) (Fin.last m).succ) ≤ _
      simp_rw [chainProduct_cons,chainState_succ,mul_assoc]
      rw [← mul_sum,mul_left_comm (r^m)]
      exact mul_le_mul_of_nonneg_left (ih _) (hP _ _ _)
    · rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrow a) (pow_nonneg hr m)

end OracleCount.GridCone
