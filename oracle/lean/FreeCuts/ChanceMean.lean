module

public import FreeCuts.Central
public import FreeCuts.ChanceGood

/-!
# The mean number of meetings

The number of observations in a flat of length `q` is binomial with mean `nq`. Given this number the
mean number of meetings in the middle third is at least a constant times its root. The mean of the
root is bounded below by the first two moments, since `√x ≥ (3x - x²)/2`.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ}

/-- `√k` is at least `√m (3 k/m - (k/m)²)/2`. -/
theorem sqrt_ge_parabola {m : ℝ} (hm : 0 < m) {k : ℝ} (hk : 0 ≤ k) :
    √m / 2 * (3 * (k / m) - (k / m) ^ 2) ≤ √k := by
  have h : √k = √m * √(k / m) := by
    rw [← Real.sqrt_mul hm.le, mul_div_cancel₀ _ hm.ne']
  have hy := Real.sqrt_nonneg (k / m)
  have hy2 : √(k / m) ^ 2 = k / m := Real.sq_sqrt (by positivity)
  set y := √(k / m)
  rw [h, ← hy2]
  have h1 : 0 ≤ y * ((y - 1) ^ 2 * (y + 2)) := by positivity
  have h2 : 3 * y ^ 2 - (y ^ 2) ^ 2 ≤ 2 * y := by nlinarith
  nlinarith [Real.sqrt_nonneg m]

/-- The binomial probabilities. -/
def binProb (n : ℕ) (q : ℝ) (k : ℕ) : ℝ := n.choose k * q ^ k * (1 - q) ^ (n - k)

theorem bin_eq (n : ℕ) (q : ℝ) (k : ℕ) : binProb n q k = (bernsteinPolynomial ℝ n k).eval q := by
  simp [binProb, bernsteinPolynomial]

theorem sum_bin (n : ℕ) (q : ℝ) : ∑ k ∈ Finset.range (n + 1), binProb n q k = 1 := by
  simpa [Polynomial.eval_finsetSum, bin_eq] using
    congrArg (Polynomial.eval q) (bernsteinPolynomial.sum ℝ n)

theorem sum_bin_mul (n : ℕ) (q : ℝ) : ∑ k ∈ Finset.range (n + 1), binProb n q k * k = n * q := by
  have := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_X, ← bin_eq, nsmul_eq_mul] at this
  rw [← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem sum_bin_sq (n : ℕ) (q : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binProb n q k * (k : ℝ) ^ 2 = n * (n - 1) * q ^ 2 + n * q := by
  have := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum_mul_smul ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_X, Polynomial.eval_pow, ← bin_eq, nsmul_eq_mul] at this
  have cast (k : ℕ) : ((k * (k - 1) : ℕ) : ℝ) = k * (k - 1) := by
    rcases k with _ | k <;> simp
  rw [← cast, ← this, ← sum_bin_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cast]; ring

/-- The mean of the root of a binomial variable with mean `nq ≥ 16`. -/
theorem sum_bin_sqrt {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) (hn : 16 ≤ n * q) :
    √(n * q) / 2 ≤ ∑ k ∈ Finset.range (n + 1), binProb n q k * (√k - 1) := by
  set m := n * q with hm
  have m0 : 0 < m := by linarith
  have hb (k) : 0 ≤ binProb n q k := by
    have : 0 ≤ 1 - q := by linarith
    unfold binProb; positivity
  have h4 : 4 ≤ √m := by apply Real.le_sqrt_of_sq_le; linarith
  have hsq : (n : ℝ) * (n - 1) * q ^ 2 + n * q ≤ m ^ 2 + m := by
    have : m ^ 2 = n * (n - 1) * q ^ 2 + n * q * q := by rw [hm]; ring
    have : 0 ≤ n * q * q := by positivity
    linarith
  calc √m / 2 ≤ √m / 2 * (3 - (m ^ 2 + m) / m ^ 2) - 1 := by
        have : (m ^ 2 + m) / m ^ 2 = 1 + 1 / m := by field_simp
        have h5 : 1 / m ≤ 1 / 16 := by gcongr
        rw [this]; nlinarith
    _ ≤ √m / 2 * (3 / m * (n * q) - (n * (n - 1) * q ^ 2 + n * q) / m ^ 2) - 1 := by
        rw [← hm, div_mul_cancel₀ _ m0.ne']; gcongr
    _ = ∑ k ∈ Finset.range (n + 1), binProb n q k *
          (√m / 2 * (3 * (k / m) - ((k : ℝ) / m) ^ 2) - 1) := by
        rw [← sum_bin_sq, ← sum_bin_mul]
        conv_lhs => rw [← sum_bin n q]
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_pow]; ring
    _ ≤ _ := by
        gcongr with k
        · exact hb k
        · exact sqrt_ge_parabola m0 (by positivity)

/-- The probability of the event `parts`, without Daniels' conditions. -/
def partWeight (α β : ℝ) (T S A : Finset (Fin n)) : ℝ :=
  (β - α) ^ T.card * (((S.card : ℝ) / T.card) ^ S.card *
    (1 - (S.card : ℝ) / T.card) ^ (T.card - S.card)) *
    (α ^ A.card * (1 - β) ^ (Tᶜ.card - A.card))

/-- The mean number of meetings in the middle third, given the observations in the flat. -/
theorem sum_middle {c : ℝ} (hc : 0 < c) (h : ∀ m : ℕ, 2 ≤ m →
    c * √m ≤ ∑ i ∈ (Finset.Ioo 0 m).filter fun i => m ≤ 3 * i ∧ 3 * i ≤ 2 * m,
      (m.choose i : ℝ) * ((i : ℝ) / m) ^ i * (1 - (i : ℝ) / m) ^ (m - i)) (T : Finset (Fin n)) :
    c * (√T.card - 1) ≤ ∑ S ∈ T.powerset.filter fun S => S.card ∈ Finset.Ioo 0 T.card ∧
      T.card ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * T.card,
      ((S.card : ℝ) / T.card) ^ S.card * (1 - (S.card : ℝ) / T.card) ^ (T.card - S.card) := by
  set m := T.card
  have pos (i : ℕ) (hi : i ≤ m) :
      0 ≤ ((i : ℝ) / m) ^ i * (1 - (i : ℝ) / m) ^ (m - i) := by
    have : (i : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)
    have : 0 ≤ 1 - (i : ℝ) / m := by linarith
    positivity
  rcases lt_or_ge m 2 with hm | hm
  · refine le_trans ?_ (Finset.sum_nonneg fun S hS => pos _ (Finset.card_le_card
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)))
    have : √(m : ℝ) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_; exact_mod_cast Nat.lt_succ_iff.mp hm
    nlinarith
  · rw [Finset.sum_filter, Finset.sum_powerset_apply_card (x := T) (f := fun i =>
      if i ∈ Finset.Ioo 0 m ∧ m ≤ 3 * i ∧ 3 * i ≤ 2 * m then
        ((i : ℝ) / m) ^ i * (1 - (i : ℝ) / m) ^ (m - i) else 0)]
    calc _ ≤ c * √m := by nlinarith
      _ ≤ _ := h m hm
      _ = ∑ i ∈ (Finset.Ioo 0 m).filter fun i => m ≤ 3 * i ∧ 3 * i ≤ 2 * m, m.choose i •
          (if i ∈ Finset.Ioo 0 m ∧ m ≤ 3 * i ∧ 3 * i ≤ 2 * m then
            ((i : ℝ) / m) ^ i * (1 - (i : ℝ) / m) ^ (m - i) else 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [ite_eq_left (Finset.mem_filter.mp hi), nsmul_eq_mul, mul_assoc]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_
          · have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hi).1).2
            exact Finset.mem_range.mpr (by omega)
          · split_ifs
            · exact nsmul_nonneg (pos i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) _
            · simp

/-- **The mean.** Summed over all index sets the probabilities are of order `√(nq)`. -/
theorem sum_weight : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (α β : ℝ), 0 ≤ α → α < β → β ≤ 1 →
    16 ≤ n * (β - α) → c * √(n * (β - α)) ≤ ∑ p ∈ partIdx n, partWeight α β p.1 p.2.1 p.2.2 := by
  obtain ⟨c, hc, h⟩ := central_sum
  refine ⟨c / 2, by positivity, fun n α β hα hαβ hβ hn => ?_⟩
  have hq : 0 < β - α := sub_pos.mpr hαβ
  have hq1 : 0 ≤ 1 - (β - α) := by linarith
  calc c / 2 * √(n * (β - α)) = c * (√(n * (β - α)) / 2) := by ring
    _ ≤ c * ∑ k ∈ Finset.range (n + 1), binProb n (β - α) k * (√k - 1) := by
        gcongr; exact sum_bin_sqrt hq (by linarith) hn
    _ = ∑ T : Finset (Fin n), (β - α) ^ T.card * (1 - (β - α)) ^ (n - T.card) *
          (c * (√T.card - 1)) := by
        have := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n))) fun k =>
          (β - α) ^ k * (1 - (β - α)) ^ (n - k) * (c * (√k - 1))
        rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
        rw [this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [binProb, nsmul_eq_mul]; ring
    _ ≤ ∑ T : Finset (Fin n), (β - α) ^ T.card * (1 - (β - α)) ^ (n - T.card) *
          ∑ S ∈ T.powerset.filter fun S => S.card ∈ Finset.Ioo 0 T.card ∧
            T.card ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * T.card,
            ((S.card : ℝ) / T.card) ^ S.card *
              (1 - (S.card : ℝ) / T.card) ^ (T.card - S.card) := by
        gcongr with T; exact sum_middle hc h T
    _ = _ := by
        rw [partIdx, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have : n - T.card = Tᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]
        simp only [partWeight]
        rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, this,
          show 1 - (β - α) = α + (1 - β) by ring]
        ring

end FreeCuts
