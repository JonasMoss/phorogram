module

public import RegularSecond.Noise.Interface

/-! # The quadratic part as a band matrix -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {K m n : ℕ} {a : ℕ → ℝ}

theorem sum_shift (m l : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, (if j + l < m then g j else 0) = ∑ j ∈ Finset.range (m - l), g j := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem sum_shift' (m l : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, (if l ≤ i then g i else 0) = ∑ j ∈ Finset.range (m - l), g (j + l) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij' (fun j => j + l) (fun i => i - l) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm <;>
    simp only [Finset.mem_filter, Finset.mem_range] <;> intros <;> omega

theorem coef_split (ha : ∀ l, K < l → a l = 0) (i j : ℕ) (c : ℝ) : coef K a m i j * c =
    (if i = j then lagTotal K a * c else 0) - ∑ l ∈ Finset.Icc 1 K, a l *
      ((if i = j then (if j + l < m then c else 0) + (if l ≤ j then c else 0) else 0)
        - (if i = j + l then c else 0) - (if j = i + l then c else 0)) := by
  unfold coef
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have h1 : i ≠ i + l := by have := (Finset.mem_Icc.mp hl).1; omega
    rw [ite_eq_right h1]
    split_ifs <;> ring
  · simp only [ite_eq_right h]
    rw [zero_sub, ← Finset.sum_neg_distrib]
    have e : ∀ l ∈ Finset.Icc 1 K, -(a l * (0 - (if i = j + l then c else 0) -
        (if j = i + l then c else 0))) = if lag i j = l then a l * c else 0 := by
      intro l hl
      have := (Finset.mem_Icc.mp hl).1
      by_cases h1 : i = j + l
      · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by simp only [lag]; omega)]; ring
      · by_cases h2 : j = i + l
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by simp only [lag]; omega)]; ring
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simp only [lag]; omega)]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
    split_ifs with h3
    · rfl
    · rw [ha _ (by simp only [Finset.mem_Icc, not_and, not_le] at h3; exact h3 (by
        simp only [lag]; omega)), zero_mul]

/-- The sum over lags is a band form, for every symmetric array in place of $x_ix_j$. -/
theorem band_sum_eq (ha : ∀ l, K < l → a l = 0) {C : ℕ → ℕ → ℝ} (hC : ∀ i j, C i j = C j i) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, coef K a m i j * C i j =
      lagTotal K a * ∑ j ∈ Finset.range m, C j j - ∑ l ∈ Finset.Icc 1 K, a l *
        ∑ j ∈ Finset.range (m - l), (C (j + l) (j + l) - 2 * C (j + l) j + C j j) := by
  simp only [coef_split ha, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hi]
  · rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [← Finset.mul_sum]
    congr 1
    have d1 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if i = j then
        (if j + l < m then C i j else 0) + (if l ≤ j then C i j else 0) else 0) =
        ∑ j ∈ Finset.range (m - l), C j j + ∑ j ∈ Finset.range (m - l), C (j + l) (j + l) := by
      rw [← sum_shift m l fun j => C j j, ← sum_shift' m l fun j => C j j, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_eq, ite_eq_left hi]
    have d2 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if i = j + l then C i j else 0) =
        ∑ j ∈ Finset.range (m - l), C (j + l) j := by
      rw [Finset.sum_comm, ← sum_shift m l fun j => C (j + l) j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]
    have d3 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if j = i + l then C i j else 0) =
        ∑ j ∈ Finset.range (m - l), C (j + l) j := by
      rw [← sum_shift m l fun j => C (j + l) j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]
      split_ifs
      · exact hC _ _
      · rfl
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, d1, d2, d3, ← Finset.mul_sum]
    ring

/-- The mean of the band form of the counts. -/
def bandMean (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (n m : ℕ) : ℝ := m / n * ∑ i ∈ Finset.range m,
  ∑ j ∈ Finset.range m, coef K a m i j * ((if i = j then pr f m i else 0) - pr f m i * pr f m j)

theorem quadPart_eq (ha : ∀ l, K < l → a l = 0) (f : ℝ → ℝ) (hn : 0 < n) (X : Fin n → ℝ) :
    quadPart K a f m X = bandForm K a n m (xi f m X) - bandMean K a f n m := by
  have h1 := band_sum_eq (m := m) ha (C := fun i j => xi f m X i * xi f m X j) fun i j => mul_comm _ _
  have h2 := band_sum_eq (m := m) ha
    (C := fun i j => (if i = j then pr f m i else 0) - pr f m i * pr f m j) fun i j => by
      by_cases h : i = j
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_comm]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have e : bandForm K a n m (xi f m X) = m / n ^ 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      coef K a m i j * (xi f m X i * xi f m X j) := by simp only [bandForm, mul_assoc]
  have e2 (T : ℝ) : m / n * T = m / n ^ 2 * (n * T) := by field_simp
  rw [e, bandMean, h1, h2, e2, ← mul_sub, quadPart]
  congr 1
  have e3 : ∀ l ∈ Finset.Icc 1 K, ∀ j, ((if j + l = j then pr f m (j + l) else 0) : ℝ) = 0 :=
    fun l hl j => ite_eq_right (by have := (Finset.mem_Icc.mp hl).1; omega)
  have e4 : ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
      ((if j + l = j + l then pr f m (j + l) else 0) - pr f m (j + l) * pr f m (j + l) -
      2 * ((if j + l = j then pr f m (j + l) else 0) - pr f m (j + l) * pr f m j) +
      ((if j = j then pr f m j else 0) - pr f m j * pr f m j)) =
      ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
        (pr f m j + pr f m (j + l) - (pr f m (j + l) - pr f m j) ^ 2) :=
    Finset.sum_congr rfl fun l hl => by
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [e3 l hl j]; simp only [ite_true]; ring
  rw [e4]
  have e5 : ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
      ((xi f m X (j + l) - xi f m X j) ^ 2
        - n * (pr f m j + pr f m (j + l) - (pr f m (j + l) - pr f m j) ^ 2)) =
      ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
        (xi f m X (j + l) * xi f m X (j + l) - 2 * (xi f m X (j + l) * xi f m X j) +
          xi f m X j * xi f m X j) - n * ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
        (pr f m j + pr f m (j + l) - (pr f m (j + l) - pr f m j) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  rw [e5, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [ite_true, pow_two]
  ring

end OracleCount.RegularSecond.Noise
