module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # An average over signs

A state is improved step by step. Step j wins c for one of the two signs at j, and it does not look
at the other signs. Then the weighted mean gain is at least c times the common weight of the two
signs, summed over the steps. -/

noncomputable section
@[expose] public section
namespace OracleCount.NoUniform

variable {M : ℕ}

/-- The signs with the one at j reversed. -/
def flip (j : Fin M) (σ : Fin M → Bool) : Fin M → Bool := Function.update σ j (!σ j)

@[simp] theorem flip_same (j : Fin M) (σ : Fin M → Bool) : flip j σ j = !σ j := by simp [flip]

theorem flip_ne {i j : Fin M} (h : j ≠ i) (σ : Fin M → Bool) : flip i σ j = σ j := by
  simp [flip, h]

@[simp] theorem flip_flip (j : Fin M) (σ : Fin M → Bool) : flip j (flip j σ) = σ := by
  funext i
  rcases eq_or_ne i j with rfl | h
  · simp
  · rw [flip_ne h, flip_ne h]

/-- Reversing one sign is a bijection. -/
theorem sum_flip (j : Fin M) (F : (Fin M → Bool) → ℝ) : ∑ σ, F (flip j σ) = ∑ σ, F σ :=
  Fintype.sum_equiv ⟨flip j, flip j, flip_flip j, flip_flip j⟩ _ _ fun _ => rfl

/-- **Improvement for one of two signs.** The loss of every admissible state is at least L. At every
step in S an admissible state can be improved by c for all signs that have a certain value s at
j. -/
theorem signs_average {α : Type*} {ok : α → Prop} {loss : α → (Fin M → Bool) → ℝ}
    {L w : (Fin M → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) {c : ℝ} (hc : 0 ≤ c)
    (low : ∀ P, ok P → ∀ σ, L σ ≤ loss P σ) (S : Finset (Fin M))
    (step : ∀ P, ok P → ∀ j ∈ S, ∃ s : Bool, ∃ P', ok P' ∧
      ∀ σ, σ j = s → loss P' σ ≤ loss P σ - c) (P : α) (hP : ok P) :
    c * ∑ j ∈ S, ∑ σ, min (w σ) (w (flip j σ)) / 2 ≤ ∑ σ, w σ * (loss P σ - L σ) := by
  classical
  suffices H : ∀ Q : (Fin M → Bool) → α, (∀ σ, ok (Q σ)) → (∀ j ∈ S, ∀ σ, Q (flip j σ) = Q σ) →
      c * ∑ j ∈ S, ∑ σ, min (w σ) (w (flip j σ)) / 2 ≤ ∑ σ, w σ * (loss (Q σ) σ - L σ) from
    H (fun _ => P) (fun _ => hP) fun _ _ _ => rfl
  induction S using Finset.induction_on with
  | empty =>
    intro Q hQ _
    simpa using Finset.sum_nonneg fun σ _ => mul_nonneg (hw σ) (sub_nonneg.mpr (low _ (hQ σ) σ))
  | insert j S hj ih =>
    intro Q hQ hf
    choose! s P' h1 h2 using fun P hP => step P hP j (Finset.mem_insert_self _ _)
    let Q' (σ) := if σ j = s (Q σ) then P' (Q σ) else Q σ
    have h3 := ih (fun P hP i hi => step P hP i (Finset.mem_insert_of_mem hi)) Q'
      (fun σ => by
        simp only [Q']; split_ifs
        · exact h1 _ (hQ σ)
        · exact hQ σ)
      (fun i hi σ => by
        have hij : j ≠ i := fun e => hj (e ▸ hi)
        simp only [Q', hf i (Finset.mem_insert_of_mem hi) σ, flip_ne hij])
    let I (σ) : ℝ := if σ j = s (Q σ) then w σ else 0
    have h4 (σ) : w σ * (loss (Q' σ) σ - L σ) + c * I σ ≤ w σ * (loss (Q σ) σ - L σ) := by
      simp only [Q', I]
      split_ifs with h
      · have := mul_le_mul_of_nonneg_left (h2 _ (hQ σ) σ h) (hw σ)
        linarith
      · linarith
    have h5 : ∑ σ, min (w σ) (w (flip j σ)) / 2 ≤ ∑ σ, I σ := by
      have e : ∑ σ, I σ = ∑ σ, (I σ + I (flip j σ)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, sum_flip]; ring
      rw [e]
      refine Finset.sum_le_sum fun σ _ => ?_
      have h6 : min (w σ) (w (flip j σ)) ≤ I σ + I (flip j σ) := by
        simp only [I, hf j (Finset.mem_insert_self _ _) σ, flip_same]
        have a := hw σ
        have b := hw (flip j σ)
        cases h : σ j <;> cases h' : s (Q σ) <;> simp
      linarith
    have h6 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h4 σ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h6
    rw [Finset.sum_insert hj, mul_add]
    linarith [mul_le_mul_of_nonneg_left h5 hc]

end OracleCount.NoUniform
