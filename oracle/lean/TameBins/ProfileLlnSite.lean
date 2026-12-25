module

public import TameBins.ProfileLlnCells
public import TameBins.SparseProbGap
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# The law of large numbers: isolated points with guards

`Site` is a block at an integer place whose guards are stated with integer distances. A site with
short guards has a positive probability that does not depend on the length of the guards
(`exists_site`). The proof counts the points in cells of length one, which are independent Poisson
variables.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open Greedy (gapLaw points time)
open TameBins.Sparse (num)

/-! ### Numbers -/

theorem bound_left (m : ℕ) : (3 / 2 : ℝ) ^ (-(3 / 2 * m + 20) : ℝ) *
    Real.exp ((3 / 2 - 1) * (m + 1)) ≤ 1 / 1000 * (9 / 10) ^ m := by
  have h1 : (3 / 2 : ℝ) ^ (-(3 / 2 * m + 20) : ℝ) =
      ((3 / 2 : ℝ) ^ (-(3 / 2) : ℝ)) ^ m * (3 / 2) ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have h2 : Real.exp ((3 / 2 - 1) * (m + 1)) = Real.exp (1 / 2) ^ m * Real.exp (1 / 2) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (1 / 2 : ℝ) ≤ 1.6488 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h4 : (3 / 2 : ℝ) ^ (-(3 / 2) : ℝ) ≤ 0.5444 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h5 : (3 / 2 : ℝ) ^ (-20 : ℝ) ≤ 1 / 3000 := by
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h6 : Real.exp (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (-(3 / 2) : ℝ) ≤ 9 / 10 :=
    (mul_le_mul h3 h4 (by positivity) (by norm_num)).trans (by norm_num)
  calc _ = (3 / 2 : ℝ) ^ (-20 : ℝ) * Real.exp (1 / 2) *
        (Real.exp (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (-(3 / 2) : ℝ)) ^ m := by
        rw [h1, h2, mul_pow]; ring
    _ ≤ (1 / 3000 * 1.6488) * (9 / 10) ^ m := by gcongr
    _ ≤ _ := by gcongr; norm_num

theorem bound_right (m : ℕ) : (2 : ℝ) ^ (-(20 + 2 * m) : ℝ) *
    Real.exp ((2 - 1) * (m + 1)) ≤ 1 / 1000 * (9 / 10) ^ m := by
  have h1 : (2 : ℝ) ^ (-(20 + 2 * m) : ℝ) = (1 / 4) ^ m * (2 : ℝ) ^ (-20 : ℝ) := by
    rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have h2 : Real.exp ((2 - 1) * (m + 1)) = Real.exp 1 ^ m * Real.exp 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h5 : (2 : ℝ) ^ (-20 : ℝ) ≤ 1 / 3000 := by
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  calc _ = (2 : ℝ) ^ (-20 : ℝ) * Real.exp 1 * (Real.exp 1 * (1 / 4)) ^ m := by
        rw [h1, h2, mul_pow]; ring
    _ ≤ (1 / 3000 * 3) * (3 * (1 / 4)) ^ m := by gcongr
    _ ≤ _ := by gcongr <;> norm_num

/-! ### Independent Poisson counts -/

/-- Independent Poisson variables with mean one. -/
def cells (W : ℕ) : Measure (Fin W → ℕ) := Measure.pi fun _ => poissonMeasure 1

instance (W : ℕ) : IsProbabilityMeasure (cells W) := by unfold cells; infer_instance

/-- The test function of one cell. -/
def test {W : ℕ} (V : Finset (Fin W)) (j₁ : Fin W) (I : Finset (Fin W)) (θ : ℝ) (j : Fin W)
    (k : ℕ) : ℝ :=
  if j ∈ V then (if k = 0 then 1 else 0) else if j = j₁ then (if k = 1 then 1 else 0) else
    if j ∈ I then θ ^ k else 1

variable {W : ℕ} {V I : Finset (Fin W)} {j₁ : Fin W} {θ : ℝ}

theorem poisson_sum (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) {a : ℝ}
    (h : HasSum (fun k : ℕ => Real.exp (-1) / k.factorial * g k) a) :
    Integrable g (poissonMeasure 1) ∧ ∫ k, g k ∂poissonMeasure 1 = a := by
  have h1 : Integrable g (poissonMeasure 1) := by
    rw [integrable_poissonMeasure_iff]
    refine h.summable.congr fun k => ?_
    rw [Real.norm_of_nonneg (hg k)]; simp
  refine ⟨h1, (hasSum_integral_poissonMeasure h1).unique ?_⟩
  simpa using h

theorem test_mean (hθ : 0 ≤ θ) (j : Fin W) : Integrable (test V j₁ I θ j) (poissonMeasure 1) ∧
    ∫ k, test V j₁ I θ j k ∂poissonMeasure 1 = if j ∈ V then Real.exp (-1) else
      if j = j₁ then Real.exp (-1) else if j ∈ I then Real.exp (θ - 1) else 1 := by
  refine poisson_sum _ (fun k => by unfold test; split_ifs <;> positivity) ?_
  have hs : ∀ θ : ℝ, HasSum (fun k : ℕ => Real.exp (-1) / k.factorial * θ ^ k)
      (Real.exp (θ - 1)) := fun θ => by
    have := (NormedSpace.expSeries_div_hasSum_exp θ).mul_left (Real.exp (-1))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at this
    convert this using 1
    · ext k; ring
    · congr 1; ring
  unfold test
  split_ifs
  · convert hasSum_single (f := fun k : ℕ => Real.exp (-1) / k.factorial *
      if k = 0 then (1 : ℝ) else 0) 0 fun k hk => by simp [hk] using 1
    simp
  · convert hasSum_single (f := fun k : ℕ => Real.exp (-1) / k.factorial *
      if k = 1 then (1 : ℝ) else 0) 1 fun k hk => by simp [hk] using 1
    simp
  · exact hs θ
  · simpa using hs 1

theorem test_prod (hθ : 0 ≤ θ) (h1 : j₁ ∉ V) (h2 : j₁ ∉ I) (h3 : Disjoint V I) :
    Integrable (fun c : Fin W → ℕ => ∏ j, test V j₁ I θ j (c j)) (cells W) ∧
    ∫ c, ∏ j, test V j₁ I θ j (c j) ∂cells W =
      Real.exp (-1) ^ (V.card + 1) * Real.exp ((θ - 1) * I.card) := by
  refine ⟨Integrable.fintype_prod fun j => (test_mean hθ j).1, ?_⟩
  rw [cells, integral_fintype_prod_eq_prod]
  simp only [(test_mean hθ _).2]
  have e : ∀ j : Fin W, (if j ∈ V then Real.exp (-1) else
      if j = j₁ then Real.exp (-1) else if j ∈ I then Real.exp (θ - 1) else 1) =
      (if j ∈ V then Real.exp (-1) else 1) * (if j = j₁ then Real.exp (-1) else 1) *
        if j ∈ I then Real.exp (θ - 1) else 1 := fun j => by
    by_cases a : j ∈ V
    · have : j ≠ j₁ := fun e => h1 (e ▸ a)
      simp [a, this, Finset.disjoint_left.1 h3 a]
    · by_cases b : j = j₁
      · subst b; simp [a, h2]
      · simp [a, b]
  simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [pow_succ, ← Real.exp_natCast_mul I.card]
  congr 2; ring

theorem cells_meas (S : Set (Fin W → ℕ)) : MeasurableSet S := S.to_countable.measurableSet

/-- The probability of the isolated point, and of an isolated point with many points in `I`. -/
theorem site_joint (hθ : 1 ≤ θ) (h1 : j₁ ∉ V) (h2 : j₁ ∉ I) (h3 : Disjoint V I) (x : ℝ) :
    (cells W).real {c | ((∀ j ∈ V, c j = 0) ∧ c j₁ = 1) ∧ x ≤ ∑ j ∈ I, (c j : ℝ)} ≤
      Real.exp (-1) ^ (V.card + 1) * (θ ^ (-x) * Real.exp ((θ - 1) * I.card)) := by
  have h0 : 0 < θ := by linarith
  obtain ⟨i1, i2⟩ := test_prod h0.le h1 h2 h3
  have h4 : (cells W).real {c | ((∀ j ∈ V, c j = 0) ∧ c j₁ = 1) ∧ x ≤ ∑ j ∈ I, (c j : ℝ)} ≤
      ∫ c, θ ^ (-x) * ∏ j, test V j₁ I θ j (c j) ∂cells W := by
    rw [← integral_indicator_one (cells_meas _)]
    refine integral_mono ((integrable_const 1).indicator (cells_meas _)) (i1.const_mul _)
      fun c => ?_
    have hp : ∀ j, 0 ≤ test V j₁ I θ j (c j) := fun j => by unfold test; split_ifs <;> positivity
    by_cases hc : c ∈ {c | ((∀ j ∈ V, c j = 0) ∧ c j₁ = 1) ∧ x ≤ ∑ j ∈ I, (c j : ℝ)}
    · rw [indicator_of_mem hc]
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      have e : ∏ j, test V j₁ I θ j (c j) = ∏ j, if j ∈ I then θ ^ c j else 1 := by
        refine Finset.prod_congr rfl fun j _ => ?_
        unfold test
        by_cases a : j ∈ V
        · simp [a, c1 j a]
        · by_cases b : j = j₁
          · subst b; simp [a, h2, c2]
          · simp [a, b]
      rw [e, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum,
        ← Real.rpow_natCast, ← Real.rpow_add h0]
      push_cast
      exact Real.one_le_rpow hθ (by linarith)
    · rw [indicator_of_notMem hc]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hp j)
  refine h4.trans_eq ?_
  rw [integral_const_mul, i2]; ring

theorem site_only (h1 : j₁ ∉ V) : (cells W).real {c | (∀ j ∈ V, c j = 0) ∧ c j₁ = 1} =
    Real.exp (-1) ^ (V.card + 1) := by
  obtain ⟨-, i2⟩ := test_prod (θ := 1) (I := ∅) zero_le_one h1 (by simp) (by simp)
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at i2
  rw [← i2, ← integral_indicator_one (cells_meas _)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  dsimp only
  by_cases hc : c ∈ {c | (∀ j ∈ V, c j = 0) ∧ c j₁ = 1}
  · rw [indicator_of_mem hc]
    refine (Finset.prod_eq_one fun j _ => ?_).symm
    unfold test
    by_cases a : j ∈ V
    · simp [a, hc.1 j a]
    · by_cases b : j = j₁
      · subst b; simp [a, hc.2]
      · simp [a, b]
  · rw [indicator_of_notMem hc]
    simp only [mem_ofPred_eq, not_and_or, not_forall] at hc
    symm
    rcases hc with ⟨j, hj, hc⟩ | hc
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [test, hj, hc])
    · exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [test, h1, hc])

end TameBins.Profile.Lln
