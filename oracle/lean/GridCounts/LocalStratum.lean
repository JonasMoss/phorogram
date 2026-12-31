module
public import GridCounts.LocalRecord
public import Count.LocalTransfer
import Mathlib.Tactic

/-! # Conditioning a window on the total sample size

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The record
contains the inside count. Thus every event read from it, even
after specifying that count, is independent of the outside count.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {P : Measure ℝ} [IsProbabilityMeasure P] {A : Set ℝ}

theorem localRecord_factor (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℝ≥0)
    (ha : MeasurableSet A) {E : Set LocalPoints} (he : MeasurableSet E) (j k : ℕ) :
    let Q := poissonSample P r
    let B := localRecord A ⁻¹' E ∩ {w | countIn A w = j}
    Q.real (B ∩ {w | countIn Aᶜ w = k}) = Q.real B * Q.real {w | countIn Aᶜ w = k} := by
  let U : LocalSets := ⟨univ,MeasurableSet.univ⟩
  let D : Set LocalPoints := E ∩ {z | z U = j}
  have hd : MeasurableSet D := he.inter (measurableSet_eq_fun (measurable_pi_apply U) measurable_const)
  have hpre : localRecord A ⁻¹' D = localRecord A ⁻¹' E ∩ {w | countIn A w = j} := by
    ext w
    simp only [D,mem_preimage,mem_inter_iff,mem_ofPred_eq,U,localRecord_total]
  have hi := (localRecord_outside P r ha).measure_inter_preimage_eq_mul D {k} hd
    (measurableSet_singleton k)
  rw [hpre,show countIn Aᶜ ⁻¹' {k} = {w | countIn Aᶜ w = k} from rfl] at hi
  simpa only [measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal hi

theorem local_stratum_le {n : ℕ} (ha : MeasurableSet A) {E : Set LocalPoints}
    (he : MeasurableSet E) {C : ℝ}
    (hc : ∀ j : ℕ, (poissonMeasure ((n:ℝ≥0)*(P Aᶜ).toNNReal)).real {j} ≤ C) :
    (poissonMeasure (n:ℝ≥0)).real {n} * (iidLaw P n).real (draw n ⁻¹' (localRecord A ⁻¹' E)) ≤
      C * (poissonSample P n).real (localRecord A ⁻¹' E) := by
  have hm := he.preimage (measurable_localRecord ha)
  rw [← poissonSample_event hm]
  refine local_transfer measurable_size (measurable_countIn ha) (measurable_countIn ha.compl)
    (ae_of_all _ (size_partition A)) hm ?_ (localRecord_factor P n ha he) n
  intro j
  have hj := hc j
  rwa [← countIn_law P n ha.compl,measureReal_def,
    Measure.map_apply (measurable_countIn ha.compl) (measurableSet_singleton j)] at hj

end OracleCount.GridCone
