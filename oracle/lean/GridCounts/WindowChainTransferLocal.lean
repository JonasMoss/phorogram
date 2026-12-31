module
public import CountClt.Field
public import Count.Condition
public import Count.LocalCounts
import Mathlib.Tactic

/-! # Local event transfer from the Poisson sample

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i) and (ii). The entire count
field inside a set of probability at most 1/2 can be used. The transfer
constant is the same for all probability laws, sample sizes and such sets.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.CLT

/-- A local count event costs a bounded factor under conditioning on
the total number of observations. -/
theorem countField_iid_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ), 0 < n →
      ∀ {S : Set ℝ}, MeasurableSet S → μ.real S ≤ 1/2 →
      ∀ E : Set Batch, MeasurableSet[countField S] E →
        (iidLaw μ n).real (draw n ⁻¹' E) ≤ C * (poissonSample μ n).real E := by
  obtain ⟨C,hC,h⟩ := poisson_atom_bounds
  refine ⟨C,hC,?_⟩
  intro μ _ n hn S hS hp E hE
  have he : MeasurableSet E := countField_le S E hE
  have hrate : (n:ℝ)/2 ≤ ((n:ℝ≥0)*(μ Sᶜ).toNNReal : ℝ≥0) := by
    rw [NNReal.coe_mul,NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,
      ← measureReal_def,measureReal_compl hS,probReal_univ]
    nlinarith
  let P := poissonSample μ n
  have hb (k : ℕ) : P.real {w | countIn Sᶜ w = k} ≤
      C * (poissonMeasure (n:ℝ≥0)).real {n} := by
    have ht := (h n hn).2 _ hrate k
    rwa [← countIn_law μ n hS.compl,measureReal_def,Measure.map_apply
      (measurable_countIn hS.compl) (measurableSet_singleton k)] at ht
  have hpos : 0 < (poissonMeasure (n:ℝ≥0)).real {n} :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (h n hn).1)
      (mul_nonneg (zero_le_one.trans hC) (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_left _ hpos
  rw [← poissonSample_event he,mul_left_comm,← mul_assoc]
  refine local_transfer measurable_size (measurable_countIn hS) (measurable_countIn hS.compl)
    (ae_of_all _ (size_partition S)) he hb ?_ n
  intro j k
  have hj : MeasurableSet[countField S] {w | countIn S w = j} :=
    countIn_field hS subset_rfl (measurableSet_singleton j)
  have hk : MeasurableSet[countField Sᶜ] {w | countIn Sᶜ w = k} :=
    countIn_field hS.compl subset_rfl (measurableSet_singleton k)
  unfold P
  simp only [measureReal_def, ((Indep_iff _ _ _).mp
    (field_indep μ n (disjoint_compl_right (a := S)))) _ _ (hE.inter hj) hk, ENNReal.toReal_mul]

theorem countField_iid_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∀ {S : Set ℝ}, MeasurableSet S → μ.real S ≤ 1/2 →
      ∀ E : Set Batch, MeasurableSet[countField S] E →
        (iidLaw μ n).real (draw n ⁻¹' E) ≤ C * (poissonSample μ n).real E := by
  obtain ⟨C,hC,h⟩ := countField_iid_uniform
  exact ⟨C,hC,h μ⟩

end OracleCount.GridCone
