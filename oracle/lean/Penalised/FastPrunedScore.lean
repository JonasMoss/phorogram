module
public import Penalised.FastBridgeScore
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! Predictable pruning in the Gaussian scale-score comparison.
The past may include a pilot and auxiliary randomness. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse
open MeasureTheory ProbabilityTheory Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

/-- The second moment after predictable selection is the unpruned
second moment times the expected number retained. For the scale
innovations Z² − 1 the common second moment is 2. -/
theorem pruned_score_second_moment (F : ℕ → MeasurableSpace Ω)
    (X : ℕ → Ω → ℝ) (keep : ℕ → Set Ω) (v : ℝ)
    (le : ∀ i, F i ≤ m) (past : Monotone F)
    (fresh : ∀ i, Indep (F i) (MeasurableSpace.comap (X i) inferInstance) μ)
    (reveal : ∀ i, Measurable[F (i+1)] (X i))
    (pred : ∀ i, MeasurableSet[F i] (keep i))
    (h₂ : ∀ i, MemLp (X i) 2 μ)
    (mean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (second : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = v)
    (n : ℕ) :
    (∫ ω, (∑ i ∈ Finset.range n, (keep i).indicator (X i) ω)^2 ∂μ) =
      v * ∑ i ∈ Finset.range n, μ.real (keep i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := fun ω => ∑ i ∈ Finset.range n, (keep i).indicator (X i) ω
    let Y := (keep n).indicator (X n)
    have hm (i) : MeasurableSet (keep i) := le i _ (pred i)
    have hs : Measurable[F n] S := by
      apply Finset.measurable_fun_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact ((reveal i).mono (past hi') le_rfl).indicator (past hi'.le _ (pred i))
    have hS : MemLp S 2 μ := memLp_finsetSum _ fun i _ => (h₂ i).indicator (hm i).nullMeasurableSet
    have hY : MemLp Y 2 μ := (h₂ n).indicator (hm n).nullMeasurableSet
    have hx := (reveal n).mono (le _) le_rfl
    have hy : (∫ ω, Y ω ^ 2 ∂μ) = v * μ.real (keep n) := by
      have hi : Measurable[F n] (1 : Ω → ℝ) := by
        let _ : MeasurableSpace Ω := F n
        exact measurable_one
      have hxx : Measurable[MeasurableSpace.comap (X n) inferInstance] (X n) :=
        measurable_iff_comap_le.mpr le_rfl
      have hd : IndepFun ((keep n).indicator (1 : Ω → ℝ)) (fun ω => X n ω ^ 2) μ :=
        indep_of_indep_of_le (fresh n) (hi.indicator (pred n)).comap_le
          (hxx.pow_const 2).comap_le
      have eq := hd.integral_fun_mul_eq_mul_integral
        (measurable_one.indicator (hm n)).aestronglyMeasurable (hx.pow_const 2).aestronglyMeasurable
      rw [integral_indicator_one (hm n), second n, mul_comm] at eq
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)) eq
      by_cases h : ω ∈ keep n <;> simp [Y, h]
    have cross : (∫ ω, S ω * Y ω ∂μ) = 0 := by
      have hd : IndepFun ((keep n).indicator S) (X n) μ :=
        indep_of_indep_of_le_left (fresh n) (hs.indicator (pred n)).comap_le
      have eq := hd.integral_fun_mul_eq_mul_integral
        ((hs.mono (le n) le_rfl).indicator (hm n)).aestronglyMeasurable hx.aestronglyMeasurable
      rw [mean n, mul_zero] at eq
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)) eq
      by_cases h : ω ∈ keep n <;> simp [Y, h]
    have hss : Integrable (fun ω => S ω ^ 2) μ := by simp_rw [sq]; exact hS.integrable_mul hS
    have hyy : Integrable (fun ω => Y ω ^ 2) μ := by simp_rw [sq]; exact hY.integrable_mul hY
    have hsy : Integrable (fun ω => S ω * Y ω) μ := hS.integrable_mul hY
    simp_rw [Finset.sum_range_succ]
    change (∫ ω, (S ω + Y ω)^2 ∂μ) = _
    simp_rw [show ∀ x y : ℝ, (x+y)^2 = x^2 + y^2 + 2*(x*y) by intros; ring]
    have hsum : Integrable (fun ω => S ω ^ 2 + Y ω ^ 2) μ := hss.add hyy
    rw [integral_add hsum (hsy.const_mul 2), integral_add hss hyy,
      integral_const_mul, cross, hy, mul_add v]
    change (∫ ω, S ω ^ 2 ∂μ) = _ at ih
    rw [ih]
    ring

/-- Pathwise pilot selection bound. The selected set may depend on the
entire vector of retained counts. -/
theorem selected_retained_bound {ι : Type*} [Fintype ι] (S : Finset ι)
    (M : ι → ℝ) {B : ℝ} (hs : (S.card : ℝ) ≤ B) :
    (∑ i ∈ S, M i)^2 ≤ B * ∑ i, M i ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) M
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  refine hc.trans (mul_le_mul hs ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  · exact le_trans (Nat.cast_nonneg _) hs

end OracleCount.Penalised.Extreme.Fast.LongResponse
