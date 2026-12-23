module

public import Tolerance.Pattern
public import Tolerance.WideVisit
import Mathlib.Tactic

/-! # The observations in visited cells of length about 1/n

As `rare_leaves_at`, with the number of observations in place of the number of rare cells. All sets
A of cells are treated at once. The bound is the number of ancestors of the cells of A, up to a
constant and a variable with mean O(log n). -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

/-- The number of observations in a cell has an exponential moment. -/
theorem cell_moment {n N : ℕ} (hN : (n:ℝ)*width N ≤ 2) (k : ℕ) :
    ∫⁻ w, ENNReal.ofReal (exp ((countIn (treeCell N 0 k) w:ℝ)/4)) ∂poissonSample uniformTime n ≤
      3 := by
  have hm : MeasurableSet (treeCell N 0 k) := measurableSet_Ioc
  have h1 := countIn_law uniformTime n hm
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, r = (n:ℝ≥0) * (uniformTime (treeCell N 0 k)).toNNReal := ⟨_, rfl⟩
  have hw := width_pos N
  have hr2 : (r:ℝ) ≤ 2 := by
    refine le_trans ?_ hN
    rw [hr]; push_cast
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    refine ENNReal.toReal_le_of_le_ofReal hw.le ((Measure.restrict_apply_le _ _).trans ?_)
    rw [treeCell, Real.volume_Ioc]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold width; ring
  rw [← hr] at h1
  have h2 : ∫⁻ w, ENNReal.ofReal (exp ((countIn (treeCell N 0 k) w:ℝ)/4))
      ∂poissonSample uniformTime n = ∫⁻ j, ENNReal.ofReal (exp ((j:ℝ)/4)) ∂poissonMeasure r := by
    rw [← h1, lintegral_map .of_discrete (measurable_countIn hm)]
  obtain ⟨h3, h4⟩ := poisson_gen r (exp_pos (1/4)).le
  have h5 (j : ℕ) : exp ((j:ℝ)/4) = exp (1/4)^j := by rw [← exp_natCast_mul]; ring_nf
  rw [h2]
  simp only [h5]
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun j => by positivity), h4,
    show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : exp (1/4) ≤ 3/2 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [← exp_natCast_mul]
    have := exp_one_lt_three
    norm_num
    linarith
  have h7 : 1 ≤ exp (1/4) := one_le_exp (by norm_num)
  have h8 : (r:ℝ)*(exp (1/4)-1) ≤ 1 := by nlinarith [r.2]
  exact (exp_le_exp.mpr h8).trans exp_one_lt_three.le

open Classical in
/-- **The observations in the cells of A**, for all sets A of cells of depth N at once. -/
theorem tree_tally : ∃ D : ℝ, 0 < D ∧ ∀ n N : ℕ, 0 < n → (n:ℝ)*width N ≤ 2 →
    ∀ {f g : ℝ → ℝ}, Dens f g →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ D*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ A : Finset ℕ, (∀ l ∈ A, l < 2^N) →
        ∑ l ∈ A, (countIn (treeCell N 0 l) (times f X):ℝ) ≤ 4*Z X + 8*(nodes N A:ℝ) := by
  obtain ⟨D, hD, henv⟩ := dens_envelope
  refine ⟨2+log D, by have := log_nonneg hD; linarith, fun n N hn hN f g hf => ?_⟩
  let q : ℝ≥0∞ := ENNReal.ofReal (exp (-2))
  let F (k : ℕ) (w : Batch) : ℝ≥0∞ := ENNReal.ofReal (exp ((countIn (treeCell N 0 k) w:ℝ)/4))
  have hq : q*3 ≤ 1 := by
    have h1 : exp (-2)*3 ≤ 1 := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (2:ℝ)]
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  have hF (k) : Measurable[regionField (treeCell N 0 k)] (F k) :=
    (Measurable.of_discrete (f := fun j : ℕ => ENNReal.ofReal (exp ((j:ℝ)/4)))).comp
      (region_count measurableSet_Ioc measurableSet_Ioc Subset.rfl)
  have hm : Measurable (treeSum q F N 0) :=
    (treeSum_measurable hF N 0).mono (region_le measurableSet_Ioc) le_rfl
  obtain ⟨Z, hZ, hZ0, hZI, hae⟩ := henv n hn (treeSum q F N 0) 1 hm le_rfl
    (by rw [ENNReal.ofReal_one]; exact treeSum_mean hF hq (fun k => cell_moment hN k) N 0) hf
  refine ⟨Z, hZ, hZ0, hZI.trans ?_, ?_⟩
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h1 := log_nonneg hn'
    have h2 := log_nonneg hD
    rw [mul_one, log_mul (by positivity) (by positivity), log_sqrt (by positivity)]
    nlinarith [mul_nonneg h1 h2]
  · filter_upwards [hae] with X hX A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [nodes, hZ0 X]
    have h1 := tree_path (q := q) (le_trans (le_mul_of_one_le_right zero_le (by norm_num)) hq) F
      (times f X) N 0 A hne fun l hl => Nat.div_eq_of_lt (hA l hl)
    have h2 : ∏ l ∈ A, F l (times f X) =
        ENNReal.ofReal (exp ((∑ l ∈ A, (countIn (treeCell N 0 l) (times f X):ℝ))/4)) := by
      rw [Finset.sum_div, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    rw [h2, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← exp_natCast_mul, ← exp_add] at h1
    have h3 := hX _ h1
    linarith

end OracleCount.Tolerance
