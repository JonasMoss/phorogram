import Greedy.Shares

/-! # Axiom audit for the first part of Theorem 2 of oracle/entries/greedy.md -/

open GreedyShares Set

/-- A concrete case: the density 3x² on the bin [1/2, 1], with slope 6x and α = 1. Every bin inside
has a best cut, so the bound is about cuts that exist. -/
example : (∃ C : ℝ, ∀ a c u, 1/2 ≤ a → a < c → c ≤ 1 → BestCut (fun x => 3*x^2) a c u →
      |u - (a+c)/2| ≤ C*(c-a)^(1+1:ℝ) ∧ |share (fun x => 6*x) a u c - 1/2| ≤ C*(c-a)^(1:ℝ)) ∧
    ∀ a c : ℝ, a < c → ∃ u, BestCut (fun x => 3*x^2) a c u := by
  refine ⟨equal_shares (A := 1/2) (D := 1) (K := 6) one_pos (fun x _ => ?_) (fun x _ y _ => ?_)
    fun x hx => ?_, fun a c h => exists_bestCut h (by fun_prop)⟩
  · exact (((hasDerivAt_pow 2 x).const_mul 3).congr_deriv (by push_cast; ring)).hasDerivWithinAt
  · rw [Real.rpow_one, ← mul_sub, abs_mul]; norm_num
  · have : (1/2:ℝ) ≤ x := hx.1
    change 6*x ≠ 0
    linarith

#check @equal_shares
#check @share_near_half
#print axioms equal_shares
#print axioms share_near_half
#print axioms exists_bestCut
