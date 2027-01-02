import PrunedTree.RoughCell

/-! # The tree for a density with a rough square

Go down from [0,1] and cut an interval if its squared distance `rest` is above its price. `down_cost` bounds the cost of
the tree that has the first J levels of these cuts. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open TameRisk (L2Dens)

variable {f : ℝ → ℝ} {n J : ℕ}

open Classical in
/-- The intervals of level j that are cut. Their parents are cut too. -/
def cuts (f : ℝ → ℝ) (n : ℕ) : ℕ → Finset ℕ
  | 0 => {k ∈ range (2^0) | price f n (0,k) < rest f (0,k)}
  | j+1 => {k ∈ range (2^(j+1)) | k/2 ∈ cuts f n j ∧ price f n (j+1,k) < rest f (j+1,k)}

/-- The intervals of level j whose parent is cut. -/
def reach (f : ℝ → ℝ) (n : ℕ) : ℕ → Finset ℕ
  | 0 => range (2^0)
  | j+1 => {k ∈ range (2^(j+1)) | k/2 ∈ cuts f n j}

theorem reach_sub (j : ℕ) : reach f n j ⊆ range (2^j) := by
  cases j
  · exact Subset.rfl
  · exact filter_subset _ _

open Classical in
theorem cuts_eq (j : ℕ) : cuts f n j = {k ∈ reach f n j | price f n (j,k) < rest f (j,k)} := by
  cases j
  · rfl
  · rw [cuts, reach, filter_filter]

theorem cuts_sub (j : ℕ) : cuts f n j ⊆ range (2^j) := by
  classical
  rw [cuts_eq]; exact (filter_subset _ _).trans (reach_sub j)

theorem cuts_lt {j k : ℕ} (h : k ∈ cuts f n j) : price f n (j,k) < rest f (j,k) := by
  classical
  rw [cuts_eq] at h; exact (mem_filter.mp h).2

theorem reach_sum (g : ℕ → ℝ) (j : ℕ) :
    ∑ k ∈ reach f n (j+1), g k = ∑ k ∈ cuts f n j, (g (2*k) + g (2*k+1)) := by
  rw [reach, sum_filter, pow_succ', sum_double]
  have e : cuts f n j = {k ∈ range (2^j) | k ∈ cuts f n j} := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (cuts_sub j)]
  conv_rhs => rw [e, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [show 2*k/2 = k by omega, show (2*k+1)/2 = k by omega]
  split_ifs <;> simp

/-- The first J levels. -/
def down (f : ℝ → ℝ) (n J : ℕ) : Finset (ℕ × ℕ) := (range J).biUnion fun j => (cuts f n j).image (Prod.mk j)

theorem mem_down {i : ℕ × ℕ} : i ∈ down f n J ↔ i.1 ∈ range J ∧ i.2 ∈ cuts f n i.1 := by
  obtain ⟨j, k⟩ := i
  simp only [down, mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, h1, k, h2, rfl, rfl⟩

theorem down_sum (g : ℕ × ℕ → ℝ) : ∑ i ∈ down f n J, g i = ∑ j ∈ range J, ∑ k ∈ cuts f n j, g (j,k) :=
  sum_finset_product _ _ _ fun _ => mem_down

theorem down_isTree (hJ : ∀ j < J, 2^j ≤ n^2) : IsTree n (down f n J) := by
  rintro ⟨j, k⟩ hi
  obtain ⟨h1, h2⟩ := mem_down.mp hi
  simp only [mem_range] at h1
  refine ⟨⟨mem_range.mp (cuts_sub j h2), hJ j h1⟩, fun h0 => mem_down.mpr ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by simp only at h0; omega⟩
  simp only [cuts, mem_filter] at h2
  exact ⟨mem_range.mpr (by simp only; omega), h2.2.1⟩

/-- One level: what is not cut costs at most its price. -/
theorem level_step (h : L2Dens f) (h0 : ∀ j k, k < 2^j → 0 ≤ price f n (j,k)) (j : ℕ) :
    ∑ k ∈ reach f n j, rest f (j,k) ≤ ∑ k ∈ cuts f n j, coef f (j,k)^2 + ∑ k ∈ reach f n (j+1), rest f (j+1,k) +
      ∑ k ∈ reach f n j, price f n (j,k) := by
  classical
  have e : ∑ k ∈ cuts f n j, rest f (j,k) =
      ∑ k ∈ cuts f n j, coef f (j,k)^2 + ∑ k ∈ reach f n (j+1), rest f (j+1,k) := by
    rw [reach_sum (fun k => rest f (j+1,k)), ← sum_add_distrib]
    exact sum_congr rfl fun k hk => rest_split h (mem_range.mp (cuts_sub j hk))
  rw [← e, cuts_eq, ← sum_filter_add_sum_filter_not (reach f n j) (fun k => price f n (j,k) < rest f (j,k))]
  refine add_le_add_right ((sum_le_sum fun k hk => not_lt.mp (mem_filter.mp hk).2).trans ?_) _
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k hk _ => h0 j k (mem_range.mp (reach_sub j hk))

theorem rest_le (h : L2Dens f) (h0 : ∀ j k, k < 2^j → 0 ≤ price f n (j,k)) (J : ℕ) :
    rest f (0,0) ≤ ∑ j ∈ range J, ∑ k ∈ cuts f n j, coef f (j,k)^2 + ∑ k ∈ reach f n J, rest f (J,k) +
      ∑ j ∈ range J, ∑ k ∈ reach f n j, price f n (j,k) := by
  induction J with
  | zero => simp [reach]
  | succ J ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [level_step h h0 J]

/-- The halves of an interval have together at most four times its price. -/
theorem price_halves (h : L2Dens f) {j k : ℕ} (hk : k < 2^j) :
    price f n (j+1, 2*k) + price f n (j+1, 2*k+1) ≤ 4 * price f n (j,k) := by
  have hm := mass_nonneg (fun x _ => h.nonneg x) hk
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have e : 4 * price f n (j,k) - (price f n (j+1, 2*k) + price f n (j+1, 2*k+1)) =
      2 * (2^j * (mass f (j,k) * Real.log n / n)) := by
    simp only [price]; rw [mass_split h.int_one hk, pow_succ]; ring
  have : 0 ≤ 2 * (2^j * (mass f (j,k) * Real.log n / n)) := by positivity
  linarith

theorem price_nonneg (h : L2Dens f) {j k : ℕ} (hk : k < 2^j) : 0 ≤ price f n (j,k) := by
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hm := mass_nonneg (fun x _ => h.nonneg x) hk
  rw [price]; positivity

/-- The price of all intervals of the first J levels whose parent is cut. -/
theorem reach_price (h : L2Dens f) (J : ℕ) : ∑ j ∈ range J, ∑ k ∈ reach f n j, price f n (j,k) ≤
    price f n (0,0) + 4 * ∑ i ∈ down f n J, price f n i := by
  have hp : ∀ j, 0 ≤ ∑ k ∈ cuts f n j, price f n (j,k) := fun j =>
    sum_nonneg fun k hk => price_nonneg h (mem_range.mp (cuts_sub j hk))
  rw [down_sum]
  cases J with
  | zero => simpa using price_nonneg h (j := 0) (k := 0) (by norm_num)
  | succ J =>
    rw [sum_range_succ', sum_range_succ (fun j => ∑ k ∈ cuts f n j, price f n (j,k)), mul_add, mul_sum]
    have h1 : ∑ j ∈ range J, ∑ k ∈ reach f n (j+1), price f n (j+1,k) ≤
        ∑ j ∈ range J, 4 * ∑ k ∈ cuts f n j, price f n (j,k) := sum_le_sum fun j _ => by
      rw [reach_sum (fun k => price f n (j+1,k)), mul_sum]
      exact sum_le_sum fun k hk => price_halves h (mem_range.mp (cuts_sub j hk))
    have h2 : ∑ k ∈ reach f n 0, price f n (0,k) = price f n (0,0) := by simp [reach]
    linarith [hp J]

theorem rest_top (h : L2Dens f) : rest f (0,0) = (∫ x in (0:ℝ)..1, f x ^ 2) - 1 := by
  have := h.mass
  rw [intervalIntegral.integral_of_le zero_le_one] at this
  simp [rest, mass, cell, this, intervalIntegral.integral_of_le]

/-- **The cost**: what counts is the price of the cuts. -/
theorem down_cost (h : L2Dens f) (J : ℕ) : cost f n (down f n J) ≤
    price f n (0,0) + 5 * ∑ i ∈ down f n J, price f n i + ∑ k ∈ reach f n J, rest f (J,k) := by
  have h5 := rest_le h (n := n) (fun _ _ hk => price_nonneg h hk) J
  have h6 := reach_price h (n := n) J
  rw [cost, bias, ← rest_top h, down_sum (fun i => coef f i ^ 2)]
  linarith

end OracleCount.PrunedTree.Good
