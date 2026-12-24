module

public import Count.Condition
public import Count.Splitting

/-! Fixed-sample expectation bounds for arbitrary finite families of disjoint
sets. The cost of conditioning does not depend on the number of sets. -/
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

theorem iid_count_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ {ι : Type} [Fintype ι] {S : ι → Set ℝ},
    (∀ i, MeasurableSet (S i)) → Pairwise (fun i j => Disjoint (S i) (S j)) →
    ∀ F : (ι → ℕ) → ℝ, (∀ k, 0 ≤ F k) → (∃ M : ℝ, ∀ k, F k ≤ M) →
    (∫ X, F (fun i => countIn (S i) (draw n X)) ∂iidLaw μ n) ≤ C * √n *
      ∫ k, F k ∂Measure.pi (fun i => poissonMeasure (n * (μ (S i)).toNNReal)) := by
  obtain ⟨C,hC,h⟩ := iid_transfer μ
  refine ⟨C,hC,?_⟩
  intro n hn ι inst S hs hd F h0 hb
  obtain ⟨M,hM⟩ := hb
  have hc : 0 ≤ C * √n := mul_nonneg (zero_le_one.trans hC) (sqrt_nonneg _)
  have hle : (iidLaw μ n).map (draw n) ≤
      ENNReal.ofReal (C * √n) • poissonSample μ n := by
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [Measure.map_apply (measurable_draw n) hE,smul_apply,smul_eq_mul,
      ← ofReal_measureReal,← ofReal_measureReal,← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal ((h n hn).1 E hE)
  let K := fun w : Batch => fun i => countIn (S i) w
  have hk : Measurable K := Measurable.of_eval fun i => measurable_countIn (hs i)
  have hf : Measurable F := measurable_of_countable F
  have hi : Integrable (F ∘ K) (poissonSample μ n) :=
    Integrable.of_bound (hf.comp hk).aestronglyMeasurable M (ae_of_all _ fun w => by
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
      exact hM _)
  have hi' := integral_mono_measure hle (ae_of_all _ fun w => h0 (K w))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  erw [integral_map (measurable_draw n).aemeasurable (hf.comp hk).aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul] at hi'
  have he : (poissonSample μ n).map K =
      Measure.pi (fun i => poissonMeasure (n * (μ (S i)).toNNReal)) := by
    have he' := (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (measurable_countIn (hs i)).aemeasurable)).mp (countIn_independent μ n hs hd)
    simpa only [fun i => countIn_law μ n (hs i)] using he'
  rw [← he, integral_map hk.aemeasurable hf.aestronglyMeasurable]
  exact hi'

end OracleCount.HaarRisk
