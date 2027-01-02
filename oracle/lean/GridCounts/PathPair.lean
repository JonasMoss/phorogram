module
public import GridCounts.PathStrong
import Mathlib.Tactic

/-! # The two Gaussian paths in Lemma 4

For oracle/notes/ratio-one-general.md, §4, passing to the data.
Keep each record with its randomized path. In the comparison law
the two joint measures factor and the slope pair keeps its true law.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

/-- Draw the path given the record and return both. -/
def recordKernel {l r : ℝ} (J : Measure (LocalPoints × WindowPath l r))
    [IsProbabilityMeasure J] :=
  (Kernel.id : Kernel LocalPoints LocalPoints) ×ₖ J.condKernel

theorem StrongWindow.record_law {f : ℝ → ℝ} {n : ℕ} {l r C δ ε : ℝ}
    {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]
    (h : StrongWindow f n l r C δ ε J) :
    recordKernel J ∘ₘ (poissonSample (densLaw f) n).map (localRecord (Ico l r)) = J := by
  rw [← h.record,recordKernel,← Measure.compProd_eq_comp_prod,J.disintegrate]

theorem idealGap.path_pair {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ}
    {l r a b C D δ ε δ' ε' e : ℝ} {S : (Fin n → ℝ) → ScorePair}
    {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]
    {L : Measure (LocalPoints × WindowPath a b)} [IsProbabilityMeasure L]
    (h : idealGap (densLaw f) n (Ico l r) (Ico a b) S e) (hs : Measurable S)
    (hj : StrongWindow f n l r C δ ε J) (hl : StrongWindow f n a b D δ' ε' L)
    (E : Set (((LocalPoints × WindowPath l r) × (LocalPoints × WindowPath a b)) × ScorePair))
    (he : MeasurableSet E) :
    |(((recordKernel J ∥ₖ recordKernel L) ∥ₖ (Kernel.id : Kernel ScorePair ScorePair)) ∘ₘ
        ((iidLaw (densLaw f) n).map (fun X => (windowPair (Ico l r) (Ico a b) X,S X)))).real E -
      ((J.prod L).prod ((iidLaw (densLaw f) n).map S)).real E| ≤ e := by
  have hJ : IsMarkovKernel (recordKernel J) := by unfold recordKernel; infer_instance
  have hL : IsMarkovKernel (recordKernel L) := by unfold recordKernel; infer_instance
  have ht := h.paths measurableSet_Ico measurableSet_Ico hs (recordKernel J) (recordKernel L) E he
  rwa [hj.record_law,hl.record_law] at ht

end OracleCount.GridCone
