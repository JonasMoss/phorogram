module

public import Count.Splitting
import Mathlib.Tactic

/-! # Expected numbers of observations with a property

In the Poisson model the expected number of observations x for which x and the other observations
have a property is r times the probability that a further independent point has it. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- The configuration without its point i. -/
def without : (w : Batch) → Fin w.1 → Batch
  | ⟨_+1, x⟩, i => ⟨_, i.removeNth x⟩

theorem countIn_without (S : Set ℝ) (w : Batch) (i : Fin w.1) [Decidable (w.2 i ∈ S)] :
    countIn S w = countIn S (without w i) + if w.2 i ∈ S then 1 else 0 := by
  obtain ⟨_ | n, x⟩ := w
  · exact i.elim0
  · simp only [countIn, without]
    rw [Fin.sum_univ_succAbove _ i, add_comm]
    congr 1
    split_ifs <;> rfl

private theorem size_atom (r : ℝ≥0) (n : ℕ) :
    poissonMeasure r {n+1} * (n+1 : ℕ) = r * poissonMeasure r {n} := by
  have h : (poissonMeasure r).real {n+1} * (n+1 : ℕ) = r * (poissonMeasure r).real {n} := by
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ]
    push_cast
    have : ((n:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
  exact h

variable {φ : ℝ × Batch → ℝ≥0∞}

private theorem one_point (hφ : Measurable φ) {n : ℕ} (i : Fin (n+1)) :
    Measurable fun x : Fin (n+1) → ℝ => φ (x i, draw n (i.removeNth x)) :=
  hφ.comp ((measurable_pi_apply i).prodMk ((measurable_draw n).comp
    (Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j))))

theorem measurable_points_sum (hφ : Measurable φ) :
    Measurable fun w : Batch => ∑ i, φ (w.2 i, without w i) := by
  refine measurable_batch fun n => ?_
  rcases n with _ | n
  · change Measurable fun x : Fin 0 → ℝ => ∑ i : Fin 0, _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact measurable_const
  · change Measurable fun x : Fin (n+1) → ℝ =>
      ∑ i : Fin (n+1), φ (x i, draw n (i.removeNth x))
    exact Finset.measurable_sum _ fun i _ => one_point hφ i

/-- **The expected number of points**, see (4.1). -/
theorem expected_points (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) (hφ : Measurable φ) :
    ∫⁻ w, ∑ i, φ (w.2 i, without w i) ∂poissonSample μ r =
      r * ∫⁻ x, ∫⁻ w, φ (x, w) ∂poissonSample μ r ∂μ := by
  have hm := measurable_points_sum hφ
  have hs (n : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => φ (p.1, draw n p.2) :=
    hφ.comp (measurable_fst.prodMk ((measurable_draw n).comp measurable_snd))
  let J (n : ℕ) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, φ (x, draw n y) ∂iidLaw μ n ∂μ
  -- one point of a sample of size n+1
  have h1 (n : ℕ) (i : Fin (n+1)) :
      ∫⁻ x, φ (x i, draw n (i.removeNth x)) ∂iidLaw μ (n+1) = J n := by
    have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
    exact (h.lintegral_comp (hs n)).trans (lintegral_prod _ (hs n).aemeasurable)
  have h2 (n : ℕ) : ∫⁻ w, ∑ i, φ (w.2 i, without w i) ∂(iidLaw μ (n+1)).map (draw (n+1)) =
      (n+1 : ℕ) * J n := by
    rw [lintegral_map hm (measurable_draw _)]
    change ∫⁻ x : Fin (n+1) → ℝ, ∑ i : Fin (n+1), φ (x i, draw n (i.removeNth x))
      ∂iidLaw μ (n+1) = _
    rw [lintegral_finsetSum _ fun i _ => one_point hφ i, Finset.sum_congr rfl fun i _ => h1 n i]
    simp
  have h0 : ∫⁻ w, ∑ i, φ (w.2 i, without w i) ∂(iidLaw μ 0).map (draw 0) = 0 := by
    rw [lintegral_map hm (measurable_draw _)]
    change ∫⁻ x : Fin 0 → ℝ, ∑ i : Fin 0, _ ∂_ = _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, lintegral_zero]
  have h3 (x : ℝ) : ∫⁻ w, φ (x, w) ∂poissonSample μ r =
      ∑' n, poissonMeasure r {n} * ∫⁻ y, φ (x, draw n y) ∂iidLaw μ n := by
    rw [poissonSample, lintegral_sum_measure]
    refine tsum_congr fun n => ?_
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_map (f := fun w => φ (x, w)) (hφ.comp measurable_prodMk_left) (measurable_draw n)]
  have h4 : ∫⁻ x, ∫⁻ w, φ (x, w) ∂poissonSample μ r ∂μ = ∑' n, poissonMeasure r {n} * J n := by
    simp only [h3]
    rw [lintegral_tsum fun n => ((hs n).lintegral_prod_right'.const_mul _).aemeasurable]
    exact tsum_congr fun n => lintegral_const_mul _ (hs n).lintegral_prod_right'
  rw [h4, poissonSample, lintegral_sum_measure, tsum_eq_zero_add' CompleteLattice.summable,
    ← ENNReal.tsum_mul_left]
  simp only [lintegral_smul_measure, smul_eq_mul, h0, h2, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, size_atom, mul_assoc]

/-- If at most one point has the property, the expected number is a probability. -/
theorem prob_unique_point (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {E : Set (ℝ × Batch)} (hE : MeasurableSet E)
    (h1 : ∀ᵐ w ∂poissonSample μ r, ∀ i j, (w.2 i, without w i) ∈ E →
      (w.2 j, without w j) ∈ E → i = j) :
    poissonSample μ r {w | ∃ i, (w.2 i, without w i) ∈ E} =
      r * ∫⁻ x, poissonSample μ r {w | (x, w) ∈ E} ∂μ := by
  classical
  have h := expected_points μ r (measurable_one.indicator hE : Measurable (E.indicator 1))
  have h2 (x : ℝ) : ∫⁻ w, E.indicator 1 (x, w) ∂poissonSample μ r =
      poissonSample μ r {w | (x, w) ∈ E} :=
    lintegral_indicator_one (measurable_prodMk_left hE)
  simp only [h2] at h
  rw [← h]
  have hm := measurable_points_sum (measurable_one.indicator hE : Measurable (E.indicator 1))
  have h3 : {w : Batch | ∃ i, (w.2 i, without w i) ∈ E} =
      (fun w : Batch => ∑ i, E.indicator (1 : ℝ × Batch → ℝ≥0∞) (w.2 i, without w i)) ⁻¹' {0}ᶜ := by
    ext w; simp [indicator_apply]
  have h4 : MeasurableSet {w : Batch | ∃ i, (w.2 i, without w i) ∈ E} := by
    rw [h3]; exact hm (measurableSet_singleton 0).compl
  rw [← lintegral_indicator_one h4]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with w hw
  by_cases hex : ∃ i, (w.2 i, without w i) ∈ E
  · obtain ⟨i, hi⟩ := hex
    rw [indicator_of_mem (show w ∈ {w : Batch | ∃ i, (w.2 i, without w i) ∈ E} from ⟨i, hi⟩),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj =>
        indicator_of_notMem (fun h => hj (hw j i h hi)) _, indicator_of_mem hi]
    rfl
  · rw [indicator_of_notMem (show w ∉ {w : Batch | ∃ i, (w.2 i, without w i) ∈ E} from hex)]
    push Not at hex
    exact (Finset.sum_eq_zero fun i _ => indicator_of_notMem (hex i) _).symm

end OracleCount.CLT
