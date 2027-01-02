module
public import GridCounts.LocalKernel
public import GridCounts.LocalParallel
public import GridCounts.LocalMap
import Mathlib.Tactic

/-! # Attaching paths independently to the two windows

For oracle/notes/ratio-one-general.md, §4, after Lemma 4.
Each kernel may return the original record along with the path.
The ideal law still factors and the two scores keep their joint law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α β γ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace Ω]

theorem local_path_gap {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure α} [IsProbabilityMeasure ν] {W : Ω → α} {S : Ω → β} {e : ℝ}
    (hw : Measurable W) (hs : Measurable S)
    (h : ∀ E : Set (α × β), MeasurableSet E →
      |μ.real {X | (W X,S X) ∈ E} - (ν.prod (μ.map S)).real E| ≤ e)
    (K : Kernel α γ) [IsMarkovKernel K] (E : Set (γ × β)) (he : MeasurableSet E) :
    |((K ∥ₖ (Kernel.id : Kernel β β)) ∘ₘ (μ.map (fun X => (W X,S X)))).real E -
      ((K ∘ₘ ν).prod (μ.map S)).real E| ≤ e := by
  have hw' := hw.prodMk hs
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hw'.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hs.aemeasurable).mpr inferInstance
  have h' (D : Set (α × β)) (hD : MeasurableSet D) :
      |(μ.map (fun X => (W X,S X))).real D - (ν.prod (μ.map S)).real D| ≤ e := by
    rw [map_measureReal_apply hw' hD]
    exact h D hD
  have ht := local_kernel_gap (K ∥ₖ (Kernel.id : Kernel β β)) h' E he
  rwa [local_parallel,Measure.id_comp] at ht

theorem idealGap.paths {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ}
    {A B : Set ℝ} {S : (Fin n → ℝ) → ScorePair} {e : ℝ}
    (h : idealGap P n A B S e) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hs : Measurable S) (K : Kernel LocalPoints α) (L : Kernel LocalPoints β)
    [IsMarkovKernel K] [IsMarkovKernel L] (E : Set ((α × β) × ScorePair))
    (he : MeasurableSet E) :
    |(((K ∥ₖ L) ∥ₖ (Kernel.id : Kernel ScorePair ScorePair)) ∘ₘ
        ((iidLaw P n).map (fun X => (windowPair A B X,S X)))).real E -
      (((K ∘ₘ (poissonSample P n).map (localRecord A)).prod
        (L ∘ₘ (poissonSample P n).map (localRecord B))).prod ((iidLaw P n).map S)).real E| ≤ e := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := poissonSample P n)
    (measurable_localRecord ha).aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := poissonSample P n)
    (measurable_localRecord hb).aemeasurable).mpr inferInstance
  have := poissonPair_prob P n ha hb
  have ht := local_path_gap (μ := iidLaw P n) (ν := poissonPair P n A B)
    (measurable_windowPair ha hb) hs h (K ∥ₖ L) E he
  rwa [poissonPair,local_parallel] at ht

end OracleCount.GridCone
