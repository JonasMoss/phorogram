module

public import RegularSecond.Select.Risk

/-! # Exact least-squares optimism for regular grids
See oracle/notes/regular-ranking.md, section 15.2. -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {m n : ℕ}

def cells (m : ℕ) (X : Fin n → ℝ) (j : ℕ) : ℝ := count (1 / m) 0 X j

def energy (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  m / (n:ℝ)^2 * ∑ j ∈ Finset.range m, cells m X j ^ 2

def population (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  m * ∑ j ∈ Finset.range m, pr f m j ^ 2

def perfect (f : ℝ → ℝ) (n m : ℕ) : ℝ := 2 * (m - population f m) / n

def penalty (m : ℕ) (X : Fin n → ℝ) : ℝ := 2 * (m - energy m X) / (n - 1 : ℝ)

def lscv (m : ℕ) (X : Fin n → ℝ) : ℝ := -energy m X + penalty m X

def exactScore (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  -energy m X + perfect f n m

theorem cells_mean (hf : UnitH1 f f') (hm : 0 < m) (n j : ℕ) :
    ∫ X, cells m X j ∂sampleLaw f n = n * pr f m j := by
  let g : ℝ → ℝ := fun x => if bin (1 / m) 0 x = (j:ℤ) then 1 else 0
  have hg : Measurable g := measurable_step _ _ fun k => if k = (j:ℤ) then (1:ℝ) else 0
  have hp := hf.isProbability
  have hs := hf.isProbability_sample n
  have hi (i : Fin n) : Integrable (fun X : Fin n → ℝ => g (X i)) (sampleLaw f n) := by
    refine Integrable.of_bound (hg.comp (measurable_pi_apply i)).aestronglyMeasurable 1 ?_
    exact .of_forall fun X => by simp only [g]; split <;> simp
  have he (i : Fin n) : ∫ X, g (X i) ∂sampleLaw f n = pr f m j := by
    have h : ∫ X, g (X i) ∂sampleLaw f n = ∫ x, f x * g x := by
      rw [← hf.integral_law g]
      exact integral_comp_eval (μ := fun _ : Fin n => volume.withDensity fun x =>
        ENNReal.ofReal (f x)) hg.aestronglyMeasurable
    rw [h, pr_eq, ← integral_indicator (measurableSet_ucell m j)]
    congr 1
    ext x
    have hi : bin (1 / m) 0 x = (j:ℤ) ↔ x ∈ ucell m j := bin_eq_iff (by positivity)
    by_cases hx : bin (1 / m) 0 x = (j:ℤ)
    · rw [indicator_of_mem (hi.mp hx)]; simp only [g, hx, ite_true, mul_one]
    · rw [indicator_of_notMem fun h => hx (hi.mpr h)]; simp only [g, hx, ite_false, mul_zero]
  have e (X : Fin n → ℝ) : cells m X j = ∑ i, g (X i) := by
    rw [cells, count_eq_sum]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => hi i, Finset.sum_congr rfl fun i _ => he i]
  simp

theorem cell_integrable (hf : UnitH1 f f') (m n j : ℕ) :
    Integrable (fun X => cells m X j) (sampleLaw f n) := by
  have := hf.isProbability_sample n
  refine Integrable.of_bound
    ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (measurable_count (1 / m) 0 n j)).aestronglyMeasurable (n:ℝ) ?_
  exact .of_forall fun X => by
    simp only [cells, Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast count_le _ _ X _

private theorem second (hf : UnitH1 f f') (hm : 0 < m) (n j : ℕ) :
    Integrable (fun X => cells m X j ^ 2) (sampleLaw f n) ∧
    (∫ X, cells m X j ^ 2 ∂sampleLaw f n) =
      n * pr f m j + ((n:ℝ)^2 - n) * pr f m j ^ 2 := by
  have := hf.isProbability_sample n
  let c := (n:ℝ) * pr f m j
  have e (X : Fin n → ℝ) : cells m X j ^ 2 =
      xi f m X j ^ 2 + 2*c*cells m X j - c^2 := by
    unfold xi cells c
    ring
  have ha := integrable_xi_sq hf m n j
  have hb := (cell_integrable hf m n j).const_mul (2*c)
  simp_rw [e]
  refine ⟨(ha.add hb).sub (integrable_const _), ?_⟩
  rw [integral_sub (show Integrable (fun X => xi f m X j ^ 2 + 2*c*cells m X j) (sampleLaw f n) from ha.add hb) (integrable_const _), integral_add ha hb,
    integral_const_mul, cells_mean hf hm, integral_xi_sq hf hm]
  simp [c]
  ring

theorem energy_mean (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) :
    Integrable (energy m) (sampleLaw f n) ∧
    (∫ X, energy m X ∂sampleLaw f n) =
      population f m + ((m:ℝ) - population f m) / n := by
  refine ⟨(integrable_finsetSum _ fun j _ => (second hf hm n j).1).const_mul _, ?_⟩
  unfold energy population
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (second hf hm n j).1,
    Finset.sum_congr rfl fun j _ => (second hf hm n j).2, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hf.sum_pr hm]
  have : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Test contrast minus training contrast, using the actual integrated loss. -/
theorem calibration (hf : UnitH1 f f') (hm : 0 < m) (hn : 1 < n) :
    (∫ X, lossAt f m X - (∫ x, f x ^ 2) - (-energy m X) ∂sampleLaw f n) =
      perfect f n m ∧
    (∫ X, penalty m X ∂sampleLaw f n) = perfect f n m := by
  have hp := hf.isProbability_sample n
  have hn' : 0 < n := by omega
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have hc : (n:ℝ)-1 ≠ 0 := by linarith
  have hs : Integrable (fun X => lossAt f m X) (sampleLaw f n) := by
    have h2 : Integrable (fun X : Fin n → ℝ => ∑ j ∈ Finset.range m, xi f m X j ^ 2)
        (sampleLaw f n) := integrable_finsetSum _ fun j _ => integrable_xi_sq hf m n j
    refine ((integrable_const (bias f (1 / m) 0)).add
      (h2.const_mul ((m:ℝ) / n^2))).congr ?_
    filter_upwards [hf.ae_mem n] with X hx using (lossAt_eq hf hm hn' hx).symm
  obtain ⟨hi,he⟩ := energy_mean hf hm hn'
  have hr : (∫ X, lossAt f m X ∂sampleLaw f n) = riskAt f n m := rfl
  constructor
  · rw [integral_sub (hs.sub' (integrable_const _)) (show Integrable (fun X => -energy m X) (sampleLaw f n) from hi.neg),
      integral_sub hs (integrable_const _), integral_neg, hr, he, riskAt_eq' hf hm hn']
    simp [perfect, population, sum_pr_sq hf hm]
    ring
  · unfold penalty
    rw [integral_div, integral_const_mul, integral_sub (integrable_const _) hi, he]
    simp [perfect]
    field_simp
    ring


/-- Summing by the cells of the grid, including the right endpoint. -/
theorem by_cell (hm : 0 < m) {X : Fin n → ℝ} (hx : Inside X) (v : ℤ → ℝ) :
    ∑ j ∈ Finset.range m, cells m X j * v j =
      ∑ i, v (bin (1 / m) 0 (X i)) := by
  simp only [cells, count_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ∃ j ∈ Finset.range m, (j:ℤ) = bin (1 / m) 0 (X i) := by
    by_contra! h
    exact cell_outside hm h ((bin_eq_iff (by positivity)).mp rfl) (hx i)
  obtain ⟨j,hj,he⟩ := he
  rw [← he]
  simp [ite_mul, Finset.sum_ite_eq, hj]

/-- Average the held-out heights obtained by subtracting each point
from the count of its own bin. -/
theorem leave_one_out (hm : 0 < m) (hn : 1 < n) {X : Fin n → ℝ} (hx : Inside X) :
    lscv m X = energy m X - 2 / n * ∑ i,
      (m:ℝ) * ((count (1 / m) 0 X (bin (1 / m) 0 (X i)):ℝ) - 1) / (n-1) := by
  have he := by_cell hm hx (fun j => (count (1 / m) 0 X j : ℝ))
  change (∑ j ∈ Finset.range m, cells m X j * cells m X j) = _ at he
  simp only [← sq] at he
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have h1 : (n:ℝ)-1 ≠ 0 := by linarith
  have h0 : (n:ℝ) ≠ 0 := by linarith
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, ← he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold lscv penalty energy
  field_simp
  ring

end OracleCount.RegularSecond.AIC
