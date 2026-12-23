module

public import Tolerance.PoissonShift
public import Tolerance.Stop
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # The pattern in one window

A window of length h in time with λ = n h expected observations is cut into eighths. In the pattern
the centred count makes six large steps, up and down in turn. For large λ the pattern has a
probability that is bounded below by an absolute constant (`pattern_exists`). -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {n : ℕ} {a b h : ℝ} {w : Batch}

theorem uniform_Ico (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    uniformTime (Ico a b) = ENNReal.ofReal (b-a) := by
  rw [uniformTime, Measure.restrict_apply measurableSet_Ico, ← Real.volume_Ico]
  refine measure_congr ?_
  filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b] with x hxa hxb
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, h.2.le.trans hb⟩⟩
  exact lt_of_le_of_lt ha (lt_of_le_of_ne h.1 (Ne.symm hxa))

/-- The count in an interval of time is a Poisson variable. -/
theorem count_poisson (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (S : Set ℕ) :
    (poissonSample uniformTime n).real (countIn (Ico a b) ⁻¹' S) =
      (poissonMeasure (n*(b-a)).toNNReal).real S := by
  have h1 := countIn_law uniformTime n (measurableSet_Ico (a := a) (b := b))
  rw [uniform_Ico ha hab hb] at h1
  have h2 : (n:ℝ≥0) * (ENNReal.ofReal (b-a)).toNNReal = (n*(b-a)).toNNReal := by
    rw [Real.toNNReal_mul (Nat.cast_nonneg n), Real.toNNReal_natCast]; rfl
  rw [h2] at h1
  rw [← h1, map_measureReal_apply (measurable_countIn measurableSet_Ico) .of_discrete]

/-- The steps of the pattern. -/
def step : Fin 6 → ℝ := ![14, -28, 28, -28, 28, -28]

/-- One eighth of a window. -/
def eighth (a h : ℝ) (k : ℕ) : Set ℝ := Ico (a+k*(h/8)) (a+(k+1:ℕ)*(h/8))

theorem eighth_sub (hh : 0 < h) (k : Fin 6) : eighth a h k ⊆ Ico a (a+h) := by
  have hk : ((k:ℕ):ℝ) ≤ 5 := by exact_mod_cast (by omega : (k:ℕ) ≤ 5)
  have hk0 : (0:ℝ) ≤ (k:ℕ) := Nat.cast_nonneg _
  refine Ico_subset_Ico (by nlinarith) ?_
  push_cast; nlinarith

/-- The pattern. -/
def patternSet (n : ℕ) (a h : ℝ) : Set Batch :=
  ⋂ k : Fin 6, countIn (eighth a h k) ⁻¹' {j : ℕ | |(j:ℝ) - n*h/8 - step k*√(n*h)| ≤ √(n*h)}

theorem pattern_region (hh : 0 < h) :
    MeasurableSet[regionField (Ico a (a+h))] (patternSet n a h) := by
  refine region_iInter (A := fun k : Fin 6 => eighth a h k) (fun k => measurableSet_Ico)
    measurableSet_Ico (eighth_sub hh) fun k => ?_
  exact region_count measurableSet_Ico measurableSet_Ico Subset.rfl .of_discrete

theorem pattern_exists : ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ ∀ (n : ℕ) (a h : ℝ), 0 ≤ a → 0 < h → a+h ≤ 1 →
    1792 ≤ √(n*h) → p₀ ≤ (poissonSample uniformTime n).real (patternSet n a h) := by
  have hp (k : Fin 6) : 0 < exp (-(8*step k^2))/2 := by positivity
  have hp1 (k : Fin 6) : exp (-(8*step k^2))/2 ≤ 1 := by
    have : exp (-(8*step k^2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg (step k)])
    linarith
  refine ⟨∏ k : Fin 6, exp (-(8*step k^2))/2, Finset.prod_pos fun k _ => hp k,
    Finset.prod_le_one₀ (fun k _ => (hp k).le) fun k _ => hp1 k, fun n a h ha hh hah hs => ?_⟩
  have hlam : 0 < n*h := Real.sqrt_pos.mp (by linarith)
  rw [patternSet, region_prod n (A := fun k : Fin 6 => eighth a h k) (fun k => measurableSet_Ico)
    (fun i j hij => ?_) (fun k => by
      unfold eighth
      exact region_count measurableSet_Ico measurableSet_Ico Subset.rfl .of_discrete)]
  · refine Finset.prod_le_prod₀ (fun k _ => (hp k).le) fun k _ => ?_
    have hk : ((k:ℕ):ℝ) ≤ 5 := by exact_mod_cast (by omega : (k:ℕ) ≤ 5)
    have hk0 : (0:ℝ) ≤ (k:ℕ) := Nat.cast_nonneg _
    have h1 := count_poisson n (a := a+k*(h/8)) (b := a+(k+1:ℕ)*(h/8)) (by positivity)
      (by push_cast; nlinarith) (by push_cast; nlinarith)
      {j : ℕ | |(j:ℝ) - n*h/8 - step k*√(n*h)| ≤ √(n*h)}
    have h2 : (n:ℝ)*(a+(k+1:ℕ)*(h/8) - (a+k*(h/8))) = n*h/8 := by push_cast; ring
    rw [h2] at h1
    unfold eighth
    rw [h1]
    refine poisson_shift ?_ hlam
    have : |step k| ≤ 28 := by
      fin_cases k <;> norm_num [step]
    linarith
  · refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h3 : (i:ℕ) ≠ j := fun h => hij (Fin.ext h)
    obtain ⟨x1, x2⟩ := hx
    obtain ⟨x3, x4⟩ := hx'
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · have : ((i+1:ℕ):ℝ) ≤ (j:ℕ) := by exact_mod_cast h4
      nlinarith
    · have : ((j+1:ℕ):ℝ) ≤ (i:ℕ) := by exact_mod_cast h4
      nlinarith

/-! ### The two weights -/

/-- The weight for the number of observations. -/
def countWt (n : ℕ) (a h : ℝ) (w : Batch) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (countIn (Ico a (a+h)) w - 2*(n*h)))

theorem countWt_region (n : ℕ) (a h : ℝ) :
    Measurable[regionField (Ico a (a+h))] (countWt n a h) := by
  have h1 := region_count (measurableSet_Ico (a := a) (b := a+h)) measurableSet_Ico Subset.rfl
  exact (Measurable.of_discrete (f := fun j : ℕ =>
    ENNReal.ofReal (exp (j - 2*(n*h))))).comp h1

theorem countWt_mean (n : ℕ) (ha : 0 ≤ a) (hh : 0 < h) (hah : a+h ≤ 1) :
    ∫⁻ w, countWt n a h w ∂poissonSample uniformTime n ≤ 1 := by
  have h1 := countIn_law uniformTime n (measurableSet_Ico (a := a) (b := a+h))
  rw [uniform_Ico ha (by linarith) hah, add_sub_cancel_left] at h1
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, r = (n:ℝ≥0) * (ENNReal.ofReal h).toNNReal := ⟨_, rfl⟩
  have hr' : (r:ℝ) = n*h := by
    rw [hr]; push_cast; congr 1; exact Real.coe_toNNReal _ hh.le
  rw [← hr] at h1
  have h2 : ∫⁻ w, countWt n a h w ∂poissonSample uniformTime n =
      ∫⁻ j, ENNReal.ofReal (exp (j - 2*(n*h))) ∂poissonMeasure r := by
    rw [← h1, lintegral_map .of_discrete (measurable_countIn measurableSet_Ico)]
    rfl
  obtain ⟨h3, h4⟩ := poisson_gen r (exp_pos 1).le
  have h5 (j : ℕ) : exp ((j:ℝ) - 2*(n*h)) = exp (-(2*(n*h))) * exp 1^j := by
    rw [← exp_natCast_mul, ← exp_add]; ring_nf
  rw [h2]
  simp only [h5]
  rw [← ofReal_integral_eq_lintegral_ofReal (h3.const_mul _)
    (ae_of_all _ fun j => by positivity), integral_const_mul, h4, ← exp_add]
  refine ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr ?_)
  rw [hr']
  have h6 := exp_one_lt_three
  have h7 : 0 ≤ (n:ℝ)*h := by positivity
  nlinarith

open Classical in
/-- The weight for the number of patterns. -/
def patWt (p₀ : ℝ) (n : ℕ) (a h : ℝ) (w : Batch) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (p₀/2 - log 2 * if w ∈ patternSet n a h then 1 else 0))

theorem patWt_region (p₀ : ℝ) (n : ℕ) (a : ℝ) (hh : 0 < h) :
    Measurable[regionField (Ico a (a+h))] (patWt p₀ n a h) := by
  classical
  have h1 : Measurable[regionField (Ico a (a+h))]
      fun w => if w ∈ patternSet n a h then (1:ℝ) else 0 :=
    Measurable.ite (pattern_region hh) measurable_const measurable_const
  exact ENNReal.measurable_ofReal.comp
    (measurable_exp.comp (measurable_const.sub (measurable_const.mul h1)))

theorem patWt_mean {p₀ : ℝ} (n : ℕ) (hh : 0 < h)
    (hp : p₀ ≤ (poissonSample uniformTime n).real (patternSet n a h)) :
    ∫⁻ w, patWt p₀ n a h w ∂poissonSample uniformTime n ≤ 1 := by
  classical
  let Q := poissonSample uniformTime n
  let S := patternSet n a h
  have hS : MeasurableSet S := region_le measurableSet_Ico _ (pattern_region hh)
  have h1 (w) : exp (p₀/2 - log 2 * if w ∈ S then 1 else 0) =
      exp (p₀/2) * (1 - 1/2*S.indicator (fun _ => (1:ℝ)) w) := by
    by_cases hw : w ∈ S
    · rw [ite_eq_left hw, indicator_of_mem hw, mul_one, exp_sub, exp_log (by norm_num)]; ring
    · rw [ite_eq_right hw, indicator_of_notMem hw]; simp
  have h2 : Integrable (S.indicator fun _ : Batch => (1:ℝ)) Q := (integrable_const _).indicator hS
  have h3 : Integrable (fun w => 1 - 1/2*S.indicator (fun _ => (1:ℝ)) w) Q :=
    (integrable_const _).sub (h2.const_mul _)
  have h4 : ∫ w, S.indicator (fun _ : Batch => (1:ℝ)) w ∂Q = Q.real S := integral_indicator_one hS
  change ∫⁻ w, ENNReal.ofReal (exp (p₀/2 - log 2 * if w ∈ S then 1 else 0)) ∂Q ≤ 1
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (h3.const_mul _) (ae_of_all _ fun w => ?_),
    integral_const_mul, integral_sub (integrable_const _) (h2.const_mul _), integral_const_mul,
    h4]
  · refine ENNReal.ofReal_le_one.mpr ?_
    simp only [integral_const, probReal_univ, one_smul]
    have h5 : 1 - 1/2*Q.real S ≤ exp (-(p₀/2)) := by
      have := add_one_le_exp (-(p₀/2))
      have hp' : p₀ ≤ Q.real S := hp
      linarith
    calc _ ≤ exp (p₀/2) * exp (-(p₀/2)) := by gcongr
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  · change 0 ≤ exp (p₀/2) * (1 - 1/2*S.indicator (fun _ => (1:ℝ)) w)
    refine mul_nonneg (exp_pos _).le ?_
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]; norm_num
    · rw [indicator_of_notMem hw]; norm_num

end OracleCount.Tolerance
