module
public import GridCounts.LocalCommonMass
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! # Coupling two laws close in total variation

For oracle/notes/ratio-one-general.md, §4, (4.1). Place the common
part of the laws on the diagonal and use the normalized product of
their residuals for the remaining mass.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem cancel_mass (μ : Measure Ω) [IsFiniteMeasure μ] :
    (μ univ)⁻¹ • (μ univ • μ) = μ := by
  by_cases h : μ univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h]
    simp
  · rw [smul_smul,ENNReal.inv_mul_cancel h (measure_ne_top _ _),one_smul]

theorem local_coupling [MeasurableEq Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {e : ℝ}
    (h : ∀ E : Set Ω, MeasurableSet E → |P.real E - Q.real E| ≤ e) :
    ∃ L : Measure (Ω × Ω), IsProbabilityMeasure L ∧
      L.map Prod.fst = P ∧ L.map Prod.snd = Q ∧ L.real {z | z.1 ≠ z.2} ≤ e := by
  let R := P ⊓ Q
  have hr : R ≤ P := inf_le_left
  have hs : R ≤ Q := inf_le_right
  have : IsFiniteMeasure R := isFiniteMeasure_of_le P hr
  let α := P - R
  let β := Q - R
  have : IsFiniteMeasure α := isFiniteMeasure_of_le P Measure.sub_le
  have : IsFiniteMeasure β := isFiniteMeasure_of_le Q Measure.sub_le
  have hm : α univ = β univ := by
    unfold α β
    rw [Measure.sub_apply MeasurableSet.univ hr,Measure.sub_apply MeasurableSet.univ hs,
      measure_univ (μ := P),measure_univ (μ := Q)]
  let X := (α univ)⁻¹ • α.prod β
  have hx : X.map Prod.fst = α := by
    unfold X
    rw [Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_fst_prod,← hm,cancel_mass]
  have hy : X.map Prod.snd = β := by
    unfold X
    rw [Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_snd_prod,hm,cancel_mass]
  let L := X + R.map Function.diag
  have hfst : L.map Prod.fst = P := by
    unfold L
    rw [Measure.map_add _ _ measurable_fst,hx,
      Measure.map_map measurable_fst measurable_diag]
    change α + R.map id = P
    rw [Measure.map_id]
    exact Measure.sub_add_cancel_of_le hr
  have hsnd : L.map Prod.snd = Q := by
    unfold L
    rw [Measure.map_add _ _ measurable_snd,hy,
      Measure.map_map measurable_snd measurable_diag]
    change β + R.map id = Q
    rw [Measure.map_id]
    exact Measure.sub_add_cancel_of_le hs
  have hL : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      (by rw [hfst]; infer_instance)
  refine ⟨L,hL,hfst,hsnd,?_⟩
  let D := {z : Ω × Ω | z.1 = z.2}
  have hd : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hdiag : R.real univ ≤ L.real D := by
    have hle : R.map Function.diag ≤ L := Measure.le_add_left le_rfl
    have hu : Function.diag ⁻¹' D = univ := eq_univ_of_forall fun _ => rfl
    rw [← hu,← map_measureReal_apply measurable_diag hd]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hle D)
  change L.real Dᶜ ≤ e
  rw [measureReal_compl hd,probReal_univ]
  linarith [(local_common_mass h).trans hdiag]

end OracleCount.GridCone
