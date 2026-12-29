module

public import GridCounts.ConeTube
import Mathlib.Tactic.MkIffOfInductiveProp

/-! # Measurability of the finite-scale spike tests

For oracle/notes/ratio-one-general.md, §3, Lemma 1. A countable grid
suffices even when the window and the ambient path space are uncountable.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {S U : Set ℝ} {Y : Ω → ℝ → ℝ}
  {t : ℝ} {g : ℕ → ℝ} {N M : ℕ}

mk_iff_of_inductive_prop OracleCount.GridCone.SpikeShape OracleCount.GridCone.spikeShape_iff

theorem spikeShape_meas (hs : S.Countable) (hy : ∀ z, Measurable (fun ω => Y ω z)) :
    MeasurableSet {ω | SpikeShape S (Y ω) t} := by
  simp only [spikeShape_iff, ofPred_and, ofPred_forall, ofPred_or]
  refine .inter (.const _) (.inter (.const _) (.inter (measurableSet_le measurable_const (hy t))
    (.inter (measurableSet_le (hy t) measurable_const) (.inter ?_ (.inter ?_ ?_)))))
  · exact .biInter hs fun z _ => .iInter fun _ =>
      measurableSet_le (continuous_abs.measurable.comp (hy z)) measurable_const
  · exact .biInter hs fun z _ => .iInter fun _ => measurableSet_le measurable_const (hy z)
  · exact .biInter hs fun z _ => .iInter fun _ => .iInter fun _ =>
      .union (.const _) (measurableSet_le measurable_const (hy z))

theorem trialGuards_meas (hs : S.Countable) (hy : ∀ z, Measurable (fun ω => Y ω z)) :
    MeasurableSet {ω | trialGuards S U (Y ω)} := by
  simp only [trialGuards, ofPred_forall]
  exact .biInter hs fun r _ => .iInter fun _ => .biInter hs fun z _ => .iInter fun _ =>
    measurableSet_le (continuous_abs.measurable.comp ((hy z).sub (hy r))) measurable_const

/-- The coarse event is measurable for every omitted radius and every list
of central sites, including lists that have yet to satisfy the mesh bounds. -/
theorem coarseTrial_meas (hs : S.Countable) (hy : ∀ z, Measurable (fun ω => Y ω z)) :
    MeasurableSet {ω | coarseTrial S U g N M (Y ω)} := by
  simp only [coarseTrial, ofPred_and, ofPred_exists, ofPred_forall]
  refine .inter (trialGuards_meas hs hy) (.iUnion fun i => .inter (.const _) (.inter (.const _)
    (.inter (spikeShape_meas hs hy) (.inter ?_ ?_))))
  · exact .iInter fun k => .iInter fun _ => measurableSet_le (hy (g i)) (hy (g k))
  · exact .iInter fun j => .iInter fun _ => .iInter fun _ =>
      measurableSet_le ((hy (g i)).add measurable_const) (hy (g j))

namespace Trial
variable (T : Trial Ω)

theorem coarse_meas (hs : T.grid.Countable) (hy : ∀ z, Measurable (fun ω => T.path ω z)) :
    MeasurableSet T.coarse :=
  coarseTrial_meas hs hy

theorem localFail_meas (hs : T.grid.Countable) (hy : ∀ z, Measurable (fun ω => T.path ω z))
    (hx : ∀ j ≤ T.N, Measurable (T.walk j)) : MeasurableSet T.localFail :=
  (T.coarse_meas hs hy).compl.union (badTip_meas hx)

theorem guardFail_meas (hs : T.grid.Countable) (hy : ∀ z, Measurable (fun ω => T.path ω z)) :
    MeasurableSet T.guardFail :=
  (T.coarse_meas hs hy).inter (trialGuards_meas (U := T.windowᶜ) hs hy).compl

end Trial
end OracleCount.GridCone
