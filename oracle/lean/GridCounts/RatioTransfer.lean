module
public import GridCounts.LLNExperiment
public import GridCounts.TieWindow
import Mathlib.Tactic

/-! # From the joint experiment back to the sample

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 1.
A statement about every minimizer need not select a measurable path.
The conditional product law gives the same outer probability to any
sample event, including events defined by quantifying over fits.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem ratio_outer {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : Measure α) [IsProbabilityMeasure P] (K : Kernel α γ) [IsMarkovKernel K]
    (E : Set α) : P.real E = (P ⊗ₘ K).real (Prod.fst ⁻¹' E) := by
  let Q := P ⊗ₘ K
  let A := (Prod.fst : α × γ → α) ⁻¹' E
  let U := toMeasurable Q A
  have hu : MeasurableSet U := measurableSet_toMeasurable _ _
  have he : P E ≤ Q A := by
    rw [← measure_toMeasurable (μ := Q) A,show Q = P ⊗ₘ K from rfl,Measure.compProd_apply hu]
    let v := fun x => K x (Prod.mk x ⁻¹' U)
    have hm : Measurable v := Kernel.measurable_kernel_prodMk_left hu
    have hsub : E ⊆ {x | 1 ≤ v x} := by
      intro x hx
      have h : Prod.mk x ⁻¹' U = univ := eq_univ_of_forall fun y =>
        subset_toMeasurable Q A (show (x,y) ∈ A from hx)
      change 1 ≤ K x (Prod.mk x ⁻¹' U)
      rw [h,measure_univ]
    refine (measure_mono hsub).trans ?_
    simpa only [one_mul] using mul_meas_ge_le_lintegral (μ := P) hm 1
  have ha : Q A ≤ P E := by
    refine (measure_mono (preimage_mono (subset_toMeasurable P E))).trans ?_
    unfold Q
    rw [← Measure.map_apply measurable_fst (measurableSet_toMeasurable _ _),
      ← Measure.fst,Measure.fst_compProd,measure_toMeasurable]
  exact congrArg ENNReal.toReal (le_antisymm he ha)

theorem ratio_markov {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [Fintype ι]
    {T ε η : ℝ} {F : ι → Ω → ℝ}
    (ht : 0 < T) (hε : 0 < ε) (hη : 0 < η) (hc : Fintype.card ι ≤ T)
    (hi : ∀ i, Integrable (F i) P) (hn : ∀ i z, 0 ≤ F i z)
    (hb : ∀ i, (∫ z, F i z ∂P) ≤ ε * η) :
    P.real {z | ε*T < ∑ i, F i z} ≤ η := by
  have hint := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hpos (z) : 0 ≤ ∑ i, F i z := Finset.sum_nonneg fun i _ => hn i z
  have hsub : {z | ε*T < ∑ i, F i z} ⊆ {z | ε*T ≤ ∑ i, F i z} := by
    intro z hz
    exact (show ε*T < ∑ i, F i z from hz).le
  refine (measureReal_mono (μ := P) hsub).trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos hε ht)
  refine (mul_meas_ge_le_integral_of_nonneg (.of_forall hpos) hint _).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (mul_pos hε hη).le).trans_eq (by ring)

end OracleCount.GridCone
