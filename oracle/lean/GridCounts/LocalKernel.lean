module
public import GridCounts.LocalCommonMass
public import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Tactic

/-! # Total variation after adding a random path

For oracle/notes/ratio-one-general.md, §4, following Lemma 4.
The common part of two laws retains its mass through a Markov
kernel. This works even for the full records of points in a window.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {e : ℝ} (K : Kernel α β) [IsMarkovKernel K]

omit [IsProbabilityMeasure P] [IsMarkovKernel K] in
private theorem local_kernel_mono {R : Measure α} (h : R ≤ P) :
    K ∘ₘ R ≤ K ∘ₘ P := by
  apply Measure.le_iff.mpr
  intro E he
  rw [Measure.bind_apply he K.aemeasurable,Measure.bind_apply he K.aemeasurable]
  exact lintegral_mono' h le_rfl

theorem local_kernel_gap (h : ∀ E : Set α, MeasurableSet E → |P.real E - Q.real E| ≤ e)
    (E : Set β) (he : MeasurableSet E) : |(K ∘ₘ P).real E - (K ∘ₘ Q).real E| ≤ e := by
  let R := K ∘ₘ (P ⊓ Q)
  have hp : R ≤ K ∘ₘ P := local_kernel_mono K inf_le_left
  have hq : R ≤ K ∘ₘ Q := local_kernel_mono K inf_le_right
  have : IsFiniteMeasure R := isFiniteMeasure_of_le _ hp
  have hR : 1-e ≤ R.real univ := by
    rw [measureReal_def,show R univ = (P ⊓ Q) univ from Measure.comp_apply_univ]
    exact local_common_mass h
  have aux {L : Measure β} [IsProbabilityMeasure L] (hle : R ≤ L) :
      R.real E ≤ L.real E ∧ R.real Eᶜ ≤ L.real Eᶜ :=
    ⟨ENNReal.toReal_mono (measure_ne_top _ _) (hle E),
     ENNReal.toReal_mono (measure_ne_top _ _) (hle Eᶜ)⟩
  have hp' := aux hp
  have hq' := aux hq
  simp only [measureReal_compl he,probReal_univ] at hp' hq'
  exact abs_le.mpr ⟨by linarith [hp'.1,hq'.2], by linarith [hq'.1,hp'.2]⟩

end OracleCount.GridCone
