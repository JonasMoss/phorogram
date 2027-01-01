import PrunedTree.RoughTree
import PrunedTree.GoodHaar

/-! # A bound for each bin gives a bound for the tree

Let T be the tree of `down`: an interval is cut if its squared distance `rest` is above its price. Suppose that the price
of each interval that is cut is at most a(I), that the numbers a(I) of one level have at most the sum A, and that the
squared distances of a level with intervals shorter than n^(-2) have at most the sum E. Then `any_tree` bounds the cost
of T. It is used three times: for a density with a rough square, for a density that is split into two parts, and for the
comparison with any bins. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open TameRisk (L2Dens)

variable {f : ℝ → ℝ} {n : ℕ}

/-- The rate of `Survey.rough_rate` and what is smaller. -/
theorem rate_facts (hn : 2 ≤ n) : 0 < Real.log n ∧ 0 < Real.log n / n ∧ Real.log n / n ≤ 1 ∧
    1 ≤ 3/2 * Real.log n ∧ 1/(n:ℝ) ≤ 9/4 * (Real.log n * (Real.log n / n)^(2/3:ℝ)) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have h2 := Real.log_two_gt_d9
  have hL : 0 < Real.log n := by linarith
  have h1 : 1 ≤ 3/2 * Real.log n := by linarith
  have hs : 0 < Real.log n / n := by positivity
  have hs1 : Real.log n / n ≤ 1 := (div_le_one hn0).mpr (by linarith [Real.log_le_sub_one_of_pos hn0])
  refine ⟨hL, hs, hs1, h1, ?_⟩
  have h3 : Real.log n / n ≤ (Real.log n / n)^(2/3:ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (Real.log n / n)]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  calc 1/(n:ℝ) ≤ (3/2 * Real.log n) * (1/n) := le_mul_of_one_le_left (by positivity) h1
    _ = 3/2 * (Real.log n / n) := by ring
    _ ≤ 3/2 * (Real.log n / n)^(2/3:ℝ) := by gcongr
    _ ≤ (3/2 * Real.log n) * (3/2 * (Real.log n / n)^(2/3:ℝ)) := le_mul_of_one_le_left (by positivity) h1
    _ = _ := by ring

theorem cell_lt (j k : ℕ) : (k:ℝ)/2^j < ((k:ℝ)+1)/2^j := by gcongr; linarith

theorem cell_len (j k : ℕ) : ((k:ℝ)+1)/2^j - (k:ℝ)/2^j = (2^j)⁻¹ := by ring

theorem cell_int {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc 0 1)) {j k : ℕ} (hk : k < 2^j) :
    IntervalIntegrable g volume ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (cell_lt j k).le).mpr
    (IntegrableOn.mono_set hg (show Set.Ioc _ _ ⊆ _ from cell_sub hk))

theorem mass_eq (g : ℝ → ℝ) (j k : ℕ) : mass g (j,k) = ∫ x in (k:ℝ)/2^j..((k:ℝ)+1)/2^j, g x :=
  (intervalIntegral.integral_of_le (cell_lt j k).le).symm

/-- The squared distance from a constant is the one from the average and a square. -/
theorem rest_const {g : ℝ → ℝ} (h1 : IntegrableOn g (Set.Ioc 0 1)) (h2 : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 1))
    {j k : ℕ} (hk : k < 2^j) (c : ℝ) :
    mass (fun x => (g x - c)^2) (j,k) = rest g (j,k) + (2^j)⁻¹ * (c - 2^j * mass g (j,k))^2 := by
  have e : ∫ x in cell (j,k), g x ^ 2 = mass (fun x => g x ^ 2) (j,k) := rfl
  rw [rest, e, mass_eq, mass_eq, mass_eq, (SharpRisk.int_sub_sq (cell_int h1 hk) (cell_int h2 hk) c).2, cell_len]
  field_simp; ring

theorem rest_le_const {g : ℝ → ℝ} (h1 : IntegrableOn g (Set.Ioc 0 1))
    (h2 : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 1)) {j k : ℕ} (hk : k < 2^j) (c : ℝ) :
    rest g (j,k) ≤ mass (fun x => (g x - c)^2) (j,k) := by
  rw [rest_const h1 h2 hk]; exact le_add_of_nonneg_right (by positivity)

theorem rest_nonneg (h : L2Dens f) {j k : ℕ} (hk : k < 2^j) : 0 ≤ rest f (j,k) := by
  have h1 := rest_const h.int_one h.int_two hk (2^j * mass f (j,k))
  rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h1
  rw [← h1]; exact setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _

/-- The sum 2u + 2v of two integrable functions. -/
theorem two_int {u v : ℝ → ℝ} (hu : IntegrableOn u (Set.Ioc 0 1)) (hv : IntegrableOn v (Set.Ioc 0 1)) :
    IntegrableOn (fun x => 2 * u x + 2 * v x) (Set.Ioc 0 1) := (hu.const_mul 2).add (hv.const_mul 2)

theorem sub_sq_int {u : ℝ → ℝ} (h1 : IntegrableOn u (Set.Ioc 0 1)) (h2 : IntegrableOn (fun x => u x ^ 2) (Set.Ioc 0 1))
    (c : ℝ) : IntegrableOn (fun x => (u x - c)^2) (Set.Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (SharpRisk.int_sub_sq
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h2) c).1

theorem mass_mono {g u : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc 0 1)) (hu : IntegrableOn u (Set.Ioc 0 1)) {j k : ℕ}
    (hk : k < 2^j) (h : ∀ x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), g x ≤ u x) : mass g (j,k) ≤ mass u (j,k) := by
  rw [mass_eq, mass_eq]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (cell_lt j k).le (cell_int hg hk) (cell_int hu hk) h

theorem mass_sq {g : ℝ → ℝ} (h1 : IntegrableOn g (Set.Ioc 0 1)) (h2 : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 1))
    {j k : ℕ} (hk : k < 2^j) : mass g (j,k)^2 ≤ (2^j)⁻¹ * mass (fun x => g x ^ 2) (j,k) := by
  have := RoughRisk.sq_int_le (cell_int h1 hk) (cell_int h2 hk) (cell_lt j k)
  rwa [cell_len, ← mass_eq, ← mass_eq] at this

theorem mass_const (c : ℝ) (j k : ℕ) : mass (fun _ => c) (j,k) = (2^j)⁻¹ * c := by
  rw [mass_eq, intervalIntegral.integral_const, cell_len, smul_eq_mul]

theorem mass_add {g u : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc 0 1)) (hu : IntegrableOn u (Set.Ioc 0 1)) {j k : ℕ}
    (hk : k < 2^j) : mass (fun x => g x + u x) (j,k) = mass g (j,k) + mass u (j,k) := by
  rw [mass_eq, mass_eq, mass_eq]
  exact intervalIntegral.integral_add (cell_int hg hk) (cell_int hu hk)

theorem mass_mul (c : ℝ) (g : ℝ → ℝ) (i : ℕ × ℕ) : mass (fun x => c * g x) i = c * mass g i :=
  integral_const_mul _ _

theorem mass_two {u v : ℝ → ℝ} (hu : IntegrableOn u (Set.Ioc 0 1)) (hv : IntegrableOn v (Set.Ioc 0 1)) {j k : ℕ}
    (hk : k < 2^j) : mass (fun x => 2 * u x + 2 * v x) (j,k) = 2 * mass u (j,k) + 2 * mass v (j,k) := by
  rw [← mass_mul, ← mass_mul, ← mass_add (hu.const_mul 2) (hv.const_mul 2) hk]

/-- A mass and a mass of squares. -/
theorem mass_young {g : ℝ → ℝ} (h1 : IntegrableOn g (Set.Ioc 0 1)) (h2 : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 1))
    {j k : ℕ} (hk : k < 2^j) (s : ℝ) :
    s * (2^j * mass g (j,k)) ≤ s^2 * 2^j + mass (fun x => g x ^ 2) (j,k) := by
  have h3 := mass_sq h1 h2 hk
  have hd : (0:ℝ) < 2^j := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ hd] at h3
  nlinarith [mul_nonneg hd.le (sq_nonneg (s - mass g (j,k)))]

theorem price_eq (f : ℝ → ℝ) (n j k : ℕ) :
    price f n (j,k) = Real.log n / n * (2^j * mass f (j,k)) + (Real.log n / n)^2 * 2^j := by rw [price]; ring

/-- The sum of the masses of a level. -/
theorem mass_sum {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc 0 1)) (j : ℕ) :
    ∑ k ∈ range (2^j), mass g (j,k) = ∫ x in (0:ℝ)..1, g x := by
  induction j with
  | zero => simp [mass, cell, intervalIntegral.integral_of_le]
  | succ j ih =>
    rw [pow_succ', sum_double, ← ih]
    exact sum_congr rfl fun k hk => (mass_split hg (mem_range.mp hk)).symm

theorem any_tree (h : L2Dens f) (hn : 2 ≤ n) {a : ℕ × ℕ → ℝ} {A E : ℝ} (h0 : ∀ j k, k < 2^j → 0 ≤ a (j,k))
    (hc : ∀ j k, k < 2^j → price f n (j,k) < rest f (j,k) → price f n (j,k) ≤ a (j,k))
    (hA : ∀ j, ∑ k ∈ range (2^j), a (j,k) ≤ A)
    (hE : ∀ j, ((2:ℝ)^j)⁻¹ ≤ (1/(n:ℝ))^2 → ∑ k ∈ range (2^j), rest f (j,k) ≤ E) :
    ∃ T, IsTree n T ∧ cost f n T ≤ 2 * (Real.log n / n) + 25 * Real.log n * A + E := by
  obtain ⟨hL, hs, hs1, hL1, -⟩ := rate_facts hn
  have hn0 : (0:ℝ) < n := by positivity
  set s := Real.log n / n with hsd
  set J := Nat.log 2 (n^2) + 1 with hJd
  have hn2 : n^2 ≠ 0 := by positivity
  have hJ : ∀ j < J, 2^j ≤ n^2 := fun j hj => Nat.pow_le_of_le_log hn2 (by omega)
  have hJ2 : n^2 < 2^J := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨down f n J, down_isTree hJ, ?_⟩
  have hA0 : 0 ≤ A := (sum_nonneg fun k hk => h0 0 k (mem_range.mp hk)).trans (hA 0)
  have hW : ∀ j, ∑ k ∈ cuts f n j, price f n (j,k) ≤ A := fun j =>
    (sum_le_sum fun k hk => hc j k (mem_range.mp (cuts_sub j hk)) (cuts_lt hk)).trans <|
      (sum_le_sum_of_subset_of_nonneg (cuts_sub j) fun k hk _ => h0 j k (mem_range.mp hk)).trans (hA j)
  have hB : ∑ k ∈ reach f n J, rest f (J,k) ≤ E := by
    refine (sum_le_sum_of_subset_of_nonneg (reach_sub J) fun k hk _ => rest_nonneg h (mem_range.mp hk)).trans (hE J ?_)
    rw [one_div, inv_pow]
    gcongr; exact_mod_cast hJ2.le
  have hJL : (J:ℝ) ≤ 5 * Real.log n := by
    have a1 : (2:ℝ)^(Nat.log 2 (n^2)) ≤ (n:ℝ)^2 := by exact_mod_cast hJ _ (Nat.lt_succ_self _)
    have a2 := Real.log_le_log (by positivity) a1
    rw [Real.log_pow, Real.log_pow] at a2
    rw [hJd]; push_cast at a2 ⊢
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n^2))]
  have h0 : price f n (0,0) ≤ 2 * s := by
    have hm : mass f (0,0) = 1 := by
      have := h.mass
      rw [intervalIntegral.integral_of_le zero_le_one] at this
      simpa [mass, cell] using this
    have e : price f n (0,0) = s + s^2 := by rw [price, hm, hsd]; ring
    rw [e]; nlinarith
  have hP : ∑ i ∈ down f n J, price f n i ≤ 5 * Real.log n * A := by
    rw [down_sum]
    calc _ ≤ J * A := (sum_le_sum fun j _ => hW j).trans (by simp)
      _ ≤ _ := by gcongr
  linarith [down_cost h (n := n) J]

end OracleCount.PrunedTree.Good
