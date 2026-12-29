module
public import CountClt.Field
public import Count.Condition
public import Count.LocalCounts
import Mathlib.Tactic

/-! # Local event transfer from the Poisson sample

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The entire count
field inside a set of probability at most 1/2 can be used. The transfer
constant is the same for all positive sample sizes and all such sets.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.CLT

/-- A local count event costs a bounded factor under conditioning on
the total number of observations. -/
theorem countField_iid_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∀ {S : Set ℝ}, MeasurableSet S → μ.real S ≤ 1/2 →
      ∀ E : Set Batch, MeasurableSet[countField S] E →
        (iidLaw μ n).real (draw n ⁻¹' E) ≤ C * (poissonSample μ n).real E := by
  obtain ⟨C,hC,h⟩ := iid_transfer μ
  refine ⟨C,hC,?_⟩
  intro n hn S hS hp E hE
  have he : MeasurableSet E := countField_le S E hE
  let f := E.indicator (1 : Batch → ℝ)
  have hf : Measurable[countField S] f := measurable_const.indicator hE
  have hpair : Measurable[countField S] fun w => (f w,countIn S w) :=
    hf.prodMk (countIn_field hS subset_rfl)
  have hind : IndepFun (fun w => (f w,countIn S w)) (countIn Sᶜ) (poissonSample μ n) :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (field_indep μ n (disjoint_compl_right (a := S)))
      (countIn_field hS.compl subset_rfl).comap_le) hpair.comap_le
  have hrate : (n:ℝ)/2 ≤ ((n:ℝ≥0)*(μ Sᶜ).toNNReal : ℝ≥0) := by
    rw [NNReal.coe_mul,NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,
      ← measureReal_def,measureReal_compl hS,probReal_univ]
    nlinarith
  have hh := ((h n hn).2 f (countIn S) (countIn Sᶜ) _
    (measurable_const.indicator he) ((integrable_const _).indicator he)
    (fun w => indicator_nonneg (fun _ _ => zero_le_one) _)
    (measurable_countIn hS) (measurable_countIn hS.compl) (ae_of_all _ (size_partition S))
    (countIn_law μ n hS.compl) hrate hind).2
  change (∫ x, (draw n ⁻¹' E).indicator (1 : (Fin n → ℝ) → ℝ) x ∂iidLaw μ n) ≤
    C * ∫ w, E.indicator 1 w ∂poissonSample μ n at hh
  rw [integral_indicator_one (he.preimage (measurable_draw n)),integral_indicator_one he] at hh
  exact hh

end OracleCount.GridCone
