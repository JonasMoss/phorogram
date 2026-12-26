module

public import PseudoRegular.MenuError
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset Real

variable {n : ℕ}

/-- Log-sum-exp approximation to the best of a finite menu of gains. -/
def menuSoft (β : ℝ) (x : Fin n → ℝ) : ℝ :=
  log (∑ i, exp (β * x i)) / β

/-- Weights of the smooth maximum. -/
def menuWeight (β : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  exp (β * x i) / ∑ j, exp (β * x j)

private theorem denom_pos (hn : 0 < n) (β : ℝ) (x : Fin n → ℝ) :
    0 < ∑ i, exp (β * x i) :=
  sum_pos (fun _ _ => exp_pos _) ⟨⟨0,hn⟩,mem_univ _⟩

private theorem exp_le_denom (β : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    exp (β * x i) ≤ ∑ j, exp (β * x j) :=
  single_le_sum (f := fun j => exp (β * x j)) (fun _ _ => (exp_pos _).le) (mem_univ i)

theorem menuWeight_pos (β : ℝ) (x : Fin n → ℝ) (i : Fin n) : 0 < menuWeight β x i :=
  div_pos (exp_pos _) (denom_pos (Nat.zero_le i.val |>.trans_lt i.isLt) β x)

theorem menuWeight_le_one (β : ℝ) (x : Fin n → ℝ) (i : Fin n) : menuWeight β x i ≤ 1 :=
  (div_le_one (denom_pos (Nat.zero_le i.val |>.trans_lt i.isLt) β x)).mpr (exp_le_denom β x i)

theorem menuWeight_sum (hn : 0 < n) (β : ℝ) (x : Fin n → ℝ) :
    ∑ i, menuWeight β x i = 1 := by
  unfold menuWeight
  rw [← sum_div, div_self (denom_pos hn β x).ne']

theorem le_menuSoft {β : ℝ} (hb : 0 < β) (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ menuSoft β x := by
  have h := log_le_log (exp_pos _) (exp_le_denom β x i)
  rw [log_exp,mul_comm] at h
  exact (le_div_iff₀ hb).mpr h

theorem menuSoft_le (hn : 0 < n) {β u : ℝ} (hb : 0 < β) {x : Fin n → ℝ}
    (hu : ∀ i, x i ≤ u) : menuSoft β x ≤ u + log n / β := by
  have h : ∑ i, exp (β*x i) ≤ ∑ _ : Fin n, exp (β*u) := by
    exact sum_le_sum fun i _ => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu i) hb.le)
  have hl := log_le_log (denom_pos hn β x) h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    log_mul (by positivity) (exp_pos _).ne',log_exp] at hl
  unfold menuSoft
  apply (div_le_iff₀ hb).mpr
  rw [add_mul,div_mul_cancel₀ _ hb.ne']
  linarith

variable {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}

private theorem denom_deriv (β : ℝ) (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => ∑ i, exp (β*x s i))
      ((∑ i, exp (β*x t i)) * (β * ∑ i, menuWeight β (x t) i * v i)) t := by
  have he : (∑ i, exp (β*x t i)) * (β * ∑ i, menuWeight β (x t) i * v i) =
      ∑ i, exp (β*x t i) * (β*v i) := by
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hp := denom_pos (Nat.zero_le i.val |>.trans_lt i.isLt) β (x t)
    unfold menuWeight
    field_simp
  rw [he]
  exact HasDerivAt.fun_sum fun i _ => ((hx i).const_mul β).exp

theorem hasDerivAt_menuSoft (hn : 0 < n) {β : ℝ} (hb : 0 < β)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => menuSoft β (x s)) (∑ i, menuWeight β (x t) i * v i) t := by
  have hp := denom_pos hn β (x t)
  have h := ((denom_deriv β hx).log hp.ne').div_const β
  rw [mul_div_cancel_left₀ _ hp.ne',mul_div_cancel_left₀ _ hb.ne'] at h
  exact h

theorem hasDerivAt_menuWeight (β : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t) (i : Fin n) :
    HasDerivAt (fun s => menuWeight β (x s) i)
      (β * menuWeight β (x t) i * (v i - ∑ j, menuWeight β (x t) j * v j)) t := by
  have hp := denom_pos (Nat.zero_le i.val |>.trans_lt i.isLt) β (x t)
  have h := ((hx i).const_mul β).exp.fun_div (denom_deriv β hx) hp.ne'
  convert h using 1
  · rfl
  unfold menuWeight
  field_simp

end OracleCount.PseudoRegular
