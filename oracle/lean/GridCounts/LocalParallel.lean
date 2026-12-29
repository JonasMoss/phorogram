module
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Independent kernels on the two ideal windows

For oracle/notes/ratio-one-general.md, §4, following Lemma 4.
Applying the two path kernels independently to the ideal windows
gives the product of their marginal path laws.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem local_parallel {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K : Kernel α γ) (L : Kernel β δ)
    [IsMarkovKernel K] [IsMarkovKernel L] :
    (K ∥ₖ L) ∘ₘ (P.prod Q) = (K ∘ₘ P).prod (L ∘ₘ Q) := by
  rw [Measure.prod_comp_right,Measure.prod_comp_left,Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp,Kernel.id_comp,Kernel.comp_id]

end OracleCount.GridCone
