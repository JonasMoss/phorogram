module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Abel's binomial identity, by induction on the degree. -/

open Finset
@[expose] public section
namespace OracleCount
/-- x(x+i)^(i-1), with value 1 at i = 0. -/
def abelWeight (x : ℝ) (i : ℕ) : ℝ := if i = 0 then 1 else x * (x + i) ^ (i - 1)

theorem abelWeight_mul {x : ℝ} {i N : ℕ} (hi : i ≤ N) (hN : N ≠ 0) :
    abelWeight x i * (x + i) ^ (N - i) = x * (x + i) ^ (N - 1) := by
  unfold abelWeight
  split_ifs with h
  · subst h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    simp [pow_succ']
  · rw [mul_assoc, ← pow_add]; congr 2; omega

theorem abel_sum (x : ℝ) (N : ℕ) : ∀ y : ℝ,
    ∑ i ∈ range (N + 1), (N.choose i : ℝ) * abelWeight x i * (y - i) ^ (N - i) = (x + y) ^ N := by
  induction N with
  | zero => intro y; simp [abelWeight]
  | succ N ih =>
    let P : ℝ → ℝ := fun y => ∑ i ∈ range (N + 2),
      ((N + 1).choose i : ℝ) * abelWeight x i * (y - i) ^ (N + 1 - i)
    have hd (y : ℝ) : HasDerivAt P ((N + 1) * (x + y) ^ N) y := by
      have h₁ : HasDerivAt P (∑ i ∈ range (N + 2), ((N + 1).choose i : ℝ) * abelWeight x i *
          (((N + 1 - i : ℕ) : ℝ) * (y - i) ^ (N + 1 - i - 1) * 1)) y := by
        apply HasDerivAt.fun_sum
        intro i _
        exact (((hasDerivAt_id y).sub_const (i : ℝ)).pow (N + 1 - i)).const_mul _
      convert h₁ using 1
      rw [sum_range_succ, ← ih y, mul_sum]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hc : ((N + 1).choose i : ℝ) * ((N + 1 - i : ℕ) : ℝ) = (N + 1) * N.choose i := by
        have h := Nat.choose_mul_succ_eq N i
        exact_mod_cast (by rw [← h, mul_comm] : (N + 1).choose i * (N + 1 - i) = (N + 1) * N.choose i)
      rw [show N + 1 - i - 1 = N - i by omega]
      linear_combination (-(abelWeight x i * (y - i) ^ (N - i))) * hc
    have hq (y : ℝ) : HasDerivAt (fun y => P y - (x + y) ^ (N + 1)) 0 y := by
      have h := (hd y).fun_sub (((hasDerivAt_id' y).const_add x).fun_pow (N + 1))
      convert h using 1
      push_cast
      simp
    have hc := is_const_of_deriv_eq_zero (fun y => (hq y).differentiableAt) (fun y => (hq y).deriv)
    have h₀ : P (-x) = 0 := by
      have h := fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (Nat.lt_succ_self N)
      have h' := congrFun h x
      rw [fwdDiff_iter_eq_sum_shift] at h'
      simp only [P]
      have : ∑ i ∈ range (N + 2), ((N + 1).choose i : ℝ) * abelWeight x i * (-x - i) ^ (N + 1 - i)
          = x * ∑ i ∈ range (N + 2), (-1 : ℝ) ^ (N + 1 - i) * (N + 1).choose i * (x + i) ^ N := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have hi' : i ≤ N + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have := abelWeight_mul (x := x) hi' (Nat.succ_ne_zero N)
        rw [show -x - (i : ℝ) = (-1) * (x + i) by ring, mul_pow]
        simp only [Nat.add_sub_cancel] at this
        linear_combination ((N + 1).choose i : ℝ) * (-1) ^ (N + 1 - i) * this
      rw [this]
      simpa using Or.inr h'
    intro y
    have := hc y (-x)
    simp only [h₀, add_neg_cancel] at this
    simpa [sub_eq_zero] using this
end OracleCount
