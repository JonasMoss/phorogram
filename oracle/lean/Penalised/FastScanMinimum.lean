module
public import Penalised.FastScanRebuild
public import Penalised.FastScanArgmin
public import Penalised.FastScanUnique
public import Penalised.FastScanRescale
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Disintegration of a Wiener segment at its actual minimum. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMinimum
open MeasureTheory ProbabilityTheory Filter Topology Real Set
open ScanRebuild ScanJoin ScanBessel ScanExtend ScanArgmin OracleCount.Penalised.Local

variable {T L : ℝ}

theorem unique_wiener (ht : 0 < T) :
    ∀ᵐ p ∂wiener.map (ScanExtend.restrict T), p ∈ unique T := by
  apply (ae_map_iff (p := fun x => x ∈ unique T)
    (restrict_meas T).aemeasurable (unique_meas ht)).mpr
  exact (ScanUnique.unique_min T).mono fun W hW => (unique_iff ht W).mpr hW

theorem recover (ht : 0 < T) :
    (mark ht ∘ segment T) =ᵐ[experiment T 0] Prod.fst := by
  filter_upwards [draw_support T 0,
    (segment_law ht).quasiMeasurePreserving.ae (unique_wiener ht)] with p hp hu
  obtain ⟨hz,ha,hb⟩ := hp
  have hc : p.1.2.2 ∈ Icc 0 T := Ioo_subset_Icc_self hz
  have he : result T 0 p T = p.1.1 := (endpoints hz ha hb p.2).2
  have hh : result T 0 p p.1.2.2 = p.1.2.1 ∧ ∀ t, p.1.2.1 ≤ result T 0 p t :=
    ScanJoin.minimum ..
  have hi : IsMinOn (result T 0 p) (Icc 0 T) p.1.2.2 :=
    isMinOn_iff.mpr fun t _ => hh.1.le.trans (hh.2 t)
  change mark ht (ScanExtend.restrict T (result T 0 p)) = p.1
  rw [mark_eq ht _ hc hi ((unique_iff ht _).mp hu),he,hh.1]

def data (ht : 0 < T) : Path → Mark := mark ht ∘ ScanExtend.restrict T

theorem data_meas (ht : 0 < T) : Measurable (data ht) :=
  (mark_meas ht).comp (restrict_meas T)

theorem data_law (ht : 0 < T) : MeasurePreserving (data ht) wiener (marks T 0) := by
  refine ⟨data_meas ht,?_⟩
  rw [data,← Measure.map_map (mark_meas ht) (restrict_meas T),← (segment_law ht).map_eq,
    Measure.map_map (mark_meas ht) (segment_meas T),Measure.map_congr (recover ht),
    experiment,Measure.map_fst_prod,measure_univ,one_smul]

theorem disintegrate (ht : 0 < T) {F : Mark → Segment T → ENNReal}
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ W, F (data ht W) (ScanExtend.restrict T W) ∂wiener) =
      ∫⁻ p, ∫⁻ X, F p (segment T (p,X)) ∂pairLaw ∂marks T 0 := by
  let J := fun w : Segment T => F (mark ht w) w
  have hj : Measurable J := hf.comp ((mark_meas ht).prodMk measurable_id)
  let U := fun p : Draw => F p.1 (segment T p)
  have hu : Measurable U := hf.comp (measurable_fst.prodMk (segment_meas T))
  calc
    _ = ∫⁻ w, J w ∂wiener.map (ScanExtend.restrict T) :=
      (lintegral_map hj (restrict_meas T)).symm
    _ = ∫⁻ p, J (segment T p) ∂experiment T 0 := ((segment_law ht).lintegral_comp hj).symm
    _ = ∫⁻ p, U p ∂experiment T 0 := by
      refine lintegral_congr_ae ?_
      filter_upwards [recover ht] with p hp
      exact congrArg (fun m => F m (segment T p)) hp
    _ = _ := lintegral_prod U hu.aemeasurable

end OracleCount.Penalised.Extreme.Fast.ScanMinimum
