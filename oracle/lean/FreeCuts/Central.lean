module

public import Mathlib

/-!
# The central binomial sum

The probability `C(m,i) (i/m)^i (1-i/m)^(m-i)` that a binomial variable is equal to its mean `i` is
at least `1/(2√m)`. At least `m/6` of the numbers `0 < i < m` lie in the middle third. So the sum
over the middle third is at least `√m / 12`.
-/

open Real Stirling
open scoped Nat
noncomputable section
@[expose] public section
namespace FreeCuts

theorem factorial_eq_stirlingSeq {k : ℕ} (hk : 0 < k) :
    (k ! : ℝ) = stirlingSeq k * (√(2 * k) * (k / exp 1) ^ k) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  rw [stirlingSeq, div_mul_cancel₀]; positivity

theorem stirlingSeq_le_one {k : ℕ} (hk : 0 < k) : stirlingSeq k ≤ exp 1 / √2 := by
  rw [← stirlingSeq_one]
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact stirlingSeq'_antitone (Nat.zero_le k)

/-- A binomial variable is equal to its mean with probability at least `1/(2√m)`. -/
theorem central_term {m i : ℕ} (h0 : 0 < i) (h1 : i < m) :
    √m / (2 * m) ≤ (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (1 - (i : ℝ) / m) ^ (m - i) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by omega⟩
  have hj : 0 < j := by omega
  have i0 : (0 : ℝ) < i := by exact_mod_cast h0
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hS := sqrt_pi_le_stirlingSeq (n := i + j) (by omega)
  have hI := stirlingSeq_le_one h0
  have hJ := stirlingSeq_le_one hj
  have pS : 0 < √π := sqrt_pos.2 pi_pos
  have pI : 0 < stirlingSeq i := pS.trans_le (sqrt_pi_le_stirlingSeq h0.ne')
  have pJ : 0 < stirlingSeq j := pS.trans_le (sqrt_pi_le_stirlingSeq hj.ne')
  have e : ((i + j).choose i : ℝ) * ((i : ℝ) / (i + j : ℕ)) ^ i *
      (1 - (i : ℝ) / (i + j : ℕ)) ^ (i + j - i) =
      stirlingSeq (i + j) * √(2 * (i + j : ℕ)) /
        ((stirlingSeq i * stirlingSeq j) * (√(2 * i) * √(2 * j))) := by
    have e1 : 1 - (i : ℝ) / (i + j : ℕ) = j / (i + j : ℕ) := by push_cast; field_simp; ring
    rw [e1, Nat.add_sub_cancel_left, Nat.cast_add_choose,
      factorial_eq_stirlingSeq h0, factorial_eq_stirlingSeq hj,
      factorial_eq_stirlingSeq (k := i + j) (by omega)]
    have : (0 : ℝ) < (i + j : ℕ) := by positivity
    have a1 : 0 < √(2 * (i : ℝ)) := by positivity
    have a2 : 0 < √(2 * (j : ℝ)) := by positivity
    simp only [div_pow, pow_add]
    field_simp
  rw [e]
  have r1 : √(2 * i) * √(2 * j) ≤ ((i + j : ℕ) : ℝ) := by
    rw [← sqrt_mul (by positivity)]
    apply sqrt_le_iff.2 ⟨by positivity, _⟩
    push_cast; nlinarith [sq_nonneg ((i : ℝ) - j)]
  have r2 : stirlingSeq i * stirlingSeq j ≤ 4 := by
    calc _ ≤ exp 1 / √2 * (exp 1 / √2) := by gcongr
      _ = exp 1 ^ 2 / 2 := by
        rw [div_mul_div_comm, mul_self_sqrt (by norm_num)]; ring
      _ ≤ 4 := by nlinarith [exp_one_lt_d9, exp_pos 1]
  have r3 : 2 * √((i + j : ℕ) : ℝ) ≤ stirlingSeq (i + j) * √(2 * (i + j : ℕ)) := by
    have : (2 : ℝ) ≤ √π * √2 := by
      rw [← sqrt_mul pi_pos.le]; apply le_sqrt_of_sq_le; nlinarith [pi_gt_three]
    calc _ ≤ √π * √2 * √((i + j : ℕ) : ℝ) := by gcongr
      _ = √π * √(2 * (i + j : ℕ)) := by rw [sqrt_mul (by norm_num)]; ring
      _ ≤ _ := by gcongr
  have m0 : (0 : ℝ) < (i + j : ℕ) := by positivity
  calc √((i + j : ℕ) : ℝ) / (2 * (i + j : ℕ)) = 2 * √((i + j : ℕ) : ℝ) / (4 * (i + j : ℕ)) := by
        field_simp; ring
    _ ≤ _ := by
      have : 0 ≤ stirlingSeq (i + j) := pS.le.trans hS
      gcongr

theorem middle_card {m : ℕ} (hm : 2 ≤ m) :
    m ≤ 6 * ((Finset.Ioo 0 m).filter fun i => m ≤ 3 * i ∧ 3 * i ≤ 2 * m).card := by
  have : Finset.Icc ((m + 2) / 3) (2 * m / 3) ⊆
      (Finset.Ioo 0 m).filter fun i => m ≤ 3 * i ∧ 3 * i ≤ 2 * m := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioo] at hi ⊢; omega
  have := Finset.card_le_card this
  rw [Nat.card_Icc] at this; omega

/-- `central_sum` with the constant `1/12`. -/
theorem central_sum_explicit {m : ℕ} (hm : 2 ≤ m) :
    1 / 12 * √m ≤ ∑ i ∈ (Finset.Ioo 0 m).filter fun i => m ≤ 3 * i ∧ 3 * i ≤ 2 * m,
      (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (1 - (i : ℝ) / m) ^ (m - i) := by
  have m0 : (0 : ℝ) < m := by positivity
  have hc : (m : ℝ) ≤ 6 * ((Finset.Ioo 0 m).filter fun i => m ≤ 3 * i ∧ 3 * i ≤ 2 * m).card := by
    exact_mod_cast middle_card hm
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (√m / (2 * m)) fun i hi => ?_)
  · rw [nsmul_eq_mul]
    calc 1 / 12 * √m = m / 6 * (√m / (2 * m)) := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
    exact central_term hi.1.1 hi.1.2

/-- **The central binomial sum.** Summed over the middle third of `0 < i < m`, the probabilities
that a binomial variable with mean `i` is equal to `i` are of order `√m`. -/
theorem central_sum : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 2 ≤ m →
    c * √m ≤ ∑ i ∈ (Finset.Ioo 0 m).filter fun i => m ≤ 3 * i ∧ 3 * i ≤ 2 * m,
      (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (1 - (i : ℝ) / m) ^ (m - i) :=
  ⟨1 / 12, by norm_num, fun _ hm => central_sum_explicit hm⟩

end FreeCuts
