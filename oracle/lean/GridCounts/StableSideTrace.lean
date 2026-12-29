module
public import GridCounts.StableSideSites
public import GridCounts.StableSlope
import Mathlib.Tactic

/-! # Testing the preceding marked chords on a centered path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A mark at i tests bin i+1. The first bin supplies the initial
slope. All previous tests are functions of the centered trace.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u b c s h : ℝ} {m : ℕ} {x : ℕ → ℝ}

def sidePrefix (u s h : ℝ) (x D : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) :=
  {W : ℝ → ℝ | ∀ i < m, |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ D i ∧
    (i ∈ P → sideContact u s h W (x (i+1)) (x (i+2)))}

theorem measurableSet_sidePrefix (hu : 0 < u) (s h : ℝ) (x D : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) :
    MeasurableSet (sidePrefix u s h x D P m) := by
  unfold sidePrefix
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.imp (MeasurableSet.const _) ?_
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.imp (MeasurableSet.const _)
    (measurableSet_sideContact hu _ _ _ _))
  unfold edgeTurn edgeSlope
  exact measurableSet_le (by fun_prop) measurable_const

theorem sideContact_trace {a d : ℝ} (hu : 0 < u) (hb : b ∈ Icc a d) (hc : c ∈ Icc a d)
    (p : Path × Path) :
    sideContact u s h (slopeTrace a d p) b c ↔ sideContact u s h (linePath p) b c := by
  unfold sideContact
  refine and_congr_right fun _ => exists_congr fun z => and_congr_right fun hz => ?_
  have h : z ∈ Icc a d := by
    obtain ⟨_,h₁,h₂⟩ := hz
    exact ⟨by linarith [hb.1],by linarith [hc.2]⟩
  have ht (v) (hv : v ∈ Icc a d) : slopeTrace a d p v = linePath p v - linePath p a :=
    by simp [slopeTrace,max_eq_right hv.1,min_eq_right hv.2]
  rw [splitChord,ht _ h,ht _ hb,ht _ hc,splitChord,sub_sub_sub_cancel_right]
  ring_nf

theorem sidePrefix_trace (hu : 0 < u) (s h : ℝ) (D : ℕ → ℝ) (P : Finset ℕ)
    (hs : ∀ i ≤ m+1, x i ∈ Icc (x 0) (x (m+1))) :
    (slopeTrace (x 0) (x (m+1))) ⁻¹' sidePrefix u s h x D P m =
      {p | linePath p ∈ sidePrefix u s h x D P m} := by
  ext p
  simp only [mem_preimage,sidePrefix,mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [edgeTurn,edgeTurn,slopeTrace_edge (hs (i+1) (by omega)) (hs (i+2) (by omega)),
    slopeTrace_edge (hs i (by omega)) (hs (i+1) (by omega)),
    sideContact_trace hu (hs (i+1) (by omega)) (hs (i+2) (by omega))]

end OracleCount.GridCone
