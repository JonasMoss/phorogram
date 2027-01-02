module
public import GridCounts.PathBridge
public import GridCounts.PathEmpirical
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # Recovering a continuous window path from a countable clock

For oracle/notes/ratio-one-general.md, §4, Gaussian approximation.
Adjoin the left endpoint to a dense sequence. Evaluation at these
times has a measurable inverse on its image.
-/

open MeasureTheory Set TopologicalSpace
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Evaluation along a dense sequence that includes the left endpoint determines the path. -/
theorem path_dense {l r : ℝ} (hlr : l ≤ r) :
    ∃ d : ℕ → Icc l r, DenseRange d ∧ (∃ i, (d i).val = l) ∧
      MeasurableEmbedding (fun v : C(↥(Icc l r),ℝ) => fun i => v (d i)) := by
  let a : Icc l r := ⟨l,left_mem_Icc.mpr hlr⟩
  have : Nonempty (Icc l r) := ⟨a⟩
  let d : ℕ → Icc l r
    | 0 => a
    | n+1 => denseSeq (Icc l r) n
  have hd : DenseRange d := by
    intro z
    refine closure_mono ?_ (denseRange_denseSeq (Icc l r) z)
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,rfl⟩
  refine ⟨d,hd,⟨0,rfl⟩,Continuous.measurableEmbedding (by fun_prop) ?_⟩
  intro v w h
  exact DFunLike.coe_injective (hd.equalizer v.continuous w.continuous h)

/-- A measurable embedding with nonempty source admits a total measurable left inverse. -/
theorem path_lift {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α]
    {f : α → β} (hf : MeasurableEmbedding f) :
    ∃ g : β → α, Measurable g ∧ Function.LeftInverse g f :=
  ⟨hf.invFun,hf.measurable_invFun,hf.leftInverse_invFun⟩

end OracleCount.GridCone
