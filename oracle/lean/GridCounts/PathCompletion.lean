module
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Completing a coupling with dominated marginals

For oracle/notes/ratio-one-general.md, §4, Gaussian approximation.
Keep a fraction 1-p of the original coupling. Both prescribed
marginals have a residual of mass p, so a normalized product fills
the gap at a cost of at most p on any failure event.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem cancel_residual_mass {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] : (ν univ)⁻¹ • (ν univ • ν) = ν := by
  by_cases h : ν univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h]
    simp
  · rw [smul_smul,ENNReal.inv_mul_cancel h (measure_ne_top _ _),one_smul]

theorem path_completion {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (α × β)} {P : Measure α} {Q : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : ENNReal.ofReal (1-p) • μ.fst ≤ P)
    (hr : ENNReal.ofReal (1-p) • μ.snd ≤ Q) :
    ∃ J : Measure (α × β), IsProbabilityMeasure J ∧ J.fst = P ∧ J.snd = Q ∧
      ∀ E : Set (α × β), MeasurableSet E → J.real E ≤ μ.real E + p := by
  let R := ENNReal.ofReal (1-p) • μ
  have hL : R.fst ≤ P := by
    unfold R
    rw [Measure.fst,Measure.map_smul _ measurable_fst.aemeasurable]
    exact hl
  have hR : R.snd ≤ Q := by
    unfold R
    rw [Measure.snd,Measure.map_smul _ measurable_snd.aemeasurable]
    exact hr
  have : IsFiniteMeasure R.fst := isFiniteMeasure_of_le P hL
  have : IsFiniteMeasure R.snd := isFiniteMeasure_of_le Q hR
  let A := P - R.fst
  let B := Q - R.snd
  have : IsFiniteMeasure A := isFiniteMeasure_of_le P Measure.sub_le
  have : IsFiniteMeasure B := isFiniteMeasure_of_le Q Measure.sub_le
  have hm : A univ = B univ := by
    unfold A B
    rw [Measure.sub_apply MeasurableSet.univ hL,Measure.sub_apply MeasurableSet.univ hR,
      measure_univ (μ := P),measure_univ (μ := Q),Measure.fst_univ,Measure.snd_univ]
  let X := (A univ)⁻¹ • A.prod B
  have hx : X.fst = A := by
    unfold X
    rw [Measure.fst,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_fst_prod,← hm,cancel_residual_mass]
  have hy : X.snd = B := by
    unfold X
    rw [Measure.snd,Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_snd_prod,hm,cancel_residual_mass]
  let J := X + R
  have hfst : J.fst = P := by
    unfold J
    rw [Measure.fst_add,hx]
    exact Measure.sub_add_cancel_of_le hL
  have hsnd : J.snd = Q := by
    unfold J
    rw [Measure.snd_add,hy]
    exact Measure.sub_add_cancel_of_le hR
  have hJ : IsProbabilityMeasure J :=
    ⟨by rw [← Measure.fst_univ,hfst,measure_univ]⟩
  refine ⟨J,hJ,hfst,hsnd,fun E he => ?_⟩
  have hle : R ≤ J := Measure.le_add_left le_rfl
  have h : R.real Eᶜ ≤ J.real Eᶜ := ENNReal.toReal_mono (measure_ne_top _ _) (hle _)
  unfold R at h
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    measureReal_compl he,measureReal_compl he,probReal_univ,probReal_univ] at h
  linarith [mul_nonneg hp (measureReal_nonneg (μ := μ) (s := E))]

end OracleCount.GridCone
