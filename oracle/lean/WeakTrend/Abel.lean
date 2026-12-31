module

public import WeakTrend.Hits
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # The first return to zero

`abel`: a case of Abel's binomial identity. With the renewal equation it gives the weight of a first
return to 0 after j cells, W(j)/j (`F_zero`). `cons_sum` is the mean of a sum over the pairs of
consecutive zeros of the path. -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

/-- An alternating sum of powers. -/
theorem alt_pow {k m : ℕ} (h : k < m) :
    ∑ l ∈ range (m+1), (m.choose l : ℝ) * (-1)^(m-l) * (l:ℝ)^k = 0 := by
  have h1 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) h) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simp only [Pi.zero_apply] at h1
  rw [← h1]
  refine sum_congr rfl fun l _ => ?_
  simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, zero_add]
  push_cast; ring

theorem abel (k : ℕ) (y : ℝ) : ∑ l ∈ Icc 1 (k+1), ((k+1).choose l : ℝ) * (l:ℝ)^(l-1) *
    (y + (k+1) - l)^(k+1-l) = (k+1) * (y + (k+1))^k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    let G (y : ℝ) : ℝ := ∑ l ∈ Icc 1 (k+1+1), ((k+1+1).choose l : ℝ) * (l:ℝ)^(l-1) *
      (y + ((k+1:ℕ)+1) - l)^(k+1+1-l) - ((k+1:ℕ)+1) * (y + ((k+1:ℕ)+1))^(k+1)
    have hG (y : ℝ) : HasDerivAt G 0 y := by
      have h1 (l : ℕ) : HasDerivAt (fun y : ℝ => ((k+1+1).choose l : ℝ) * (l:ℝ)^(l-1) *
          (y + ((k+1:ℕ)+1) - l)^(k+1+1-l)) (((k+1+1).choose l : ℝ) * (l:ℝ)^(l-1) *
          ((k+1+1-l : ℕ) * (y + ((k+1:ℕ)+1) - l)^(k+1+1-l-1) * 1)) y :=
        ((((hasDerivAt_id y).add_const _).sub_const _).pow _).const_mul _
      have h2 : HasDerivAt (fun y : ℝ => ((k+1:ℕ)+1:ℝ) * (y + ((k+1:ℕ)+1))^(k+1))
          (((k+1:ℕ)+1:ℝ) * ((k+1:ℕ) * (y + ((k+1:ℕ)+1))^(k+1-1) * 1)) y :=
        (((hasDerivAt_id y).add_const _).pow _).const_mul _
      have h3 := (HasDerivAt.fun_sum fun l (_ : l ∈ Icc 1 (k+1+1)) => h1 l).sub h2
      convert h3 using 1
      rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ k+1+1), sum_insert (by simp)]
      have h4 : ∑ l ∈ Icc 1 (k+1), ((k+1+1).choose l : ℝ) * (l:ℝ)^(l-1) *
          ((k+1+1-l : ℕ) * (y + ((k+1:ℕ)+1) - l)^(k+1+1-l-1) * 1) =
          (k+1+1) * ∑ l ∈ Icc 1 (k+1), ((k+1).choose l : ℝ) * (l:ℝ)^(l-1) *
            (y + 1 + (k+1) - l)^(k+1-l) := by
        rw [mul_sum]
        refine sum_congr rfl fun l hl => ?_
        have hl' := mem_Icc.mp hl
        have h5 : ((k+1+1).choose l : ℝ) * (k+1+1-l : ℕ) = (k+1+1) * (k+1).choose l := by
          have := Nat.choose_mul_succ_eq (k+1) l
          rw [mul_comm (k+1+1 : ℝ)]
          exact_mod_cast this.symm
        rw [show k+1+1-l-1 = k+1-l by omega,
          show y + ((k+1:ℕ)+1:ℝ) - l = y + 1 + (k+1) - l by push_cast; ring]
        linear_combination ((l:ℝ)^(l-1) * (y + 1 + (k+1) - l)^(k+1-l)) * h5
      rw [h4, ih]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
      push_cast; ring
    have h0 : G (-((k+1:ℕ)+1)) = 0 := by
      simp only [G, neg_add_cancel, zero_sub]
      rw [zero_pow (by omega), mul_zero, sub_zero]
      have h1 := alt_pow (show k+1 < k+1+1 by omega)
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h1
      simp only [Nat.cast_zero, zero_pow (show k+1 ≠ 0 by omega), mul_zero, zero_add] at h1
      rw [← h1]
      refine sum_congr (by ext l; simp only [mem_Icc, mem_Ico]; omega) fun l hl => ?_
      have hl' := mem_Icc.mp hl
      rw [neg_pow (l:ℝ), mul_assoc, mul_assoc, mul_left_comm ((l:ℝ)^(l-1)), ← pow_add,
        show l-1+(k+1+1-l) = k+1 by omega]
    have h1 := is_const_of_deriv_eq_zero (fun y => (hG y).differentiableAt)
      (fun y => (hG y).deriv) y (-((k+1:ℕ)+1))
    rw [h0] at h1
    simp only [G] at h1
    linarith

/-- The renewal equation holds with W(j)/j. -/
theorem abel_W {k : ℕ} (hk : 0 < k) : W k = ∑ j ∈ Icc 1 k, W j / j * W (k-j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := abel m 0
  have hf : (0:ℝ) < (m+1).factorial := by exact_mod_cast (m+1).factorial_pos
  rw [W, div_eq_iff hf.ne', sum_mul]
  have e : ((m.succ : ℕ):ℝ)^m.succ = (m+1) * (0 + (m+1))^m := by
    rw [Nat.succ_eq_add_one, pow_succ]; push_cast; ring
  rw [e, ← h]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_Icc.mp hl
  have h1 : (((m+1).choose l : ℕ) : ℝ) = (m+1).factorial/(l.factorial * (m+1-l).factorial) := by
    rw [Nat.choose_eq_factorial_div_factorial hl'.2,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hl'.2) (by positivity)]
    push_cast; rfl
  have h2 : (l:ℝ)^l = l * (l:ℝ)^(l-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hl'.1]
  have h3 : (0:ℝ) < l := by exact_mod_cast hl'.1
  have h4 : ((m.succ - l : ℕ) : ℝ) = 0 + (m+1) - l := by
    rw [Nat.cast_sub hl'.2]; push_cast; ring
  rw [h1, W, W, h2, h4]
  simp only [Nat.succ_eq_add_one]
  field_simp

/-- **The first return to 0.** -/
theorem F_zero {k : ℕ} (hk : 0 < k) : F 0 k = W k / k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 := renewal hk
    rw [abel_W hk] at h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_eq_add_one, ← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ m+1),
      sum_insert (by simp), sum_insert (by simp)] at h1
    have h2 : ∑ j ∈ Icc 1 m, W j / j * W (m+1-j) = ∑ j ∈ Icc 1 m, F 0 j * W (m+1-j) :=
      sum_congr rfl fun j hj => by
        have := mem_Icc.mp hj
        rw [ih j (by omega) (by omega)]
    have h0 : W 0 = 1 := by simp [W]
    rw [h2] at h1
    simp only [Nat.sub_self, h0, mul_one] at h1
    simp only [Nat.succ_eq_add_one]
    linarith

/-! ### Consecutive zeros -/

/-- i and i+j are consecutive zeros of the path from 0. -/
def Cons (i j : ℕ) (l : List ℕ) : Prop := At0 0 i l ∧ First 0 j (l.drop i)

theorem tot_cons {n i j : ℕ} (hj : 0 < j) (h : i + j ≤ n) :
    tot n n (fun l => ind (Cons i j l)) = W i * (W j / j) * W (n-i-j) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := at0_markov (a := 0) (j := i) (N := j+N) (r := i+(j+N)) (by push_cast; ring)
    fun l => ind (First 0 j l)
  have h2 := first_markov (a := 0) (j := j) (N := N) (r := j+N) (by push_cast; ring) fun _ => 1
  have h3 := tot_visit (a := 0) (k := i) (N := 0) (r := i) (by simp)
  simp only [mul_one, ← W_eq, F_zero hj] at h1 h2
  have h0 : W 0 = 1 := by simp [W]
  simp only [add_zero, h0, mul_one, sub_zero, Int.toNat_natCast, Nat.cast_nonneg, ite_true] at h1 h3
  rw [h2, h3] at h1
  rw [show i+j+N-i-j = N by omega, add_assoc]
  simp only [Cons, ind_and]
  have h4 : W i = (i:ℝ)^i/i.factorial := rfl
  rw [h1, h4]; ring

end OracleCount.WeakTrend
