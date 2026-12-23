import LinearTime.Risk

/-! One pass with two indexed additions per observation. -/
noncomputable section
namespace LinearTime

def bump {α : Type} [Add α] (a : ℕ → α) (i : ℕ) (v : α) : ℕ → α :=
  Function.update a i (a i + v)

/-- The empirical grid uses the extra endpoint slot G for x = 1. -/
def scatter (M G : ℕ) : (n : ℕ) → (Fin n → ℝ) → Summary × (ℕ → ℝ)
  | 0, _ => (0,0)
  | n+1, X =>
    let a := scatter M G n (fun i => X i.castSucc)
    let x := X (Fin.last n)
    let j := bucket M x
    (bump a.1 j (weights (M*x-j)),bump a.2 ⌊G*x⌋₊ 1)

theorem scatter_eq (M G n : ℕ) (X : Fin n → ℝ) :
    scatter M G n X = (sums M X,counts G X) := by
  induction n with
  | zero =>
    rw [scatter]
    apply Prod.ext <;> funext j <;> simp [sums,counts]
  | succ n ih =>
    rw [scatter]
    simp only [ih]
    apply Prod.ext <;> funext j
    · simp only [bump,sums,Finset.sum_filter,Fin.sum_univ_castSucc]
      by_cases h : bucket M (X (Fin.last n)) = j
      · subst j; simp
      · rw [Function.update_of_ne (Ne.symm h)]
        simp [h,sums,Finset.sum_filter]
    · simp only [bump,counts,Fin.sum_univ_castSucc]
      by_cases h : ⌊G*X (Fin.last n)⌋₊ = j
      · subst j; simp
      · rw [Function.update_of_ne (Ne.symm h)]
        simp [h,counts]

end LinearTime
