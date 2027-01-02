module

public import RegularSecond.Aggregate.PhaseSharp
public import RegularSecond.Aggregate.PhaseFinish

/-! # The frozen empirical eight-phase selector recovers discrete hindsight -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f f' : ℝ → ℝ}

/-- With probability tending to one, the selected count and phase uniquely minimize
realized loss over every positive integer count and all eight phases. -/
theorem exact_eight_phase (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (ht : Integrable f' ∨ LogMoment f (1/2)) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ Recovers f X}) atTop (𝓝 0) := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  exact exact_of_sharp hf hs D hv (sharp_likely hf hs D hv
    (ht.imp_left fun h => h.congr hv.symm))

end OracleCount.RegularSecond.Aggregate.Phases
