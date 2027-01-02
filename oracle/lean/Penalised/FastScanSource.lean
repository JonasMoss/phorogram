module
public import Penalised.FastScanLowerShift
import Mathlib.Tactic

/-! The lower shift acts on exterior data and one motion. Restricting
the two ramp increments makes inverse images of completed-law events
measurable in the completion, by the positive density comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSource
open MeasureTheory Filter Set Real ScanRamp ScanTile ScanMove
open OracleCount.Penalised.Local

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsFiniteMeasure ν]
    {o p d δ A : ℝ}

def source (o p d δ A : ℝ) (E : Set (Ξ × Path)) : Set (Ξ × Path) :=
  {q | (q.1,bump o p d δ q.2) ∈ E ∧
    |q.2 (o+d)-q.2 o| ≤ A ∧ |q.2 (p+d)-q.2 p| ≤ A}

theorem source_meas (o p d δ A : ℝ) {E : Set (Ξ × Path)} (he : MeasurableSet E) :
    MeasurableSet (source o p d δ A E) := by
  change MeasurableSet ((fun q : Ξ × Path => (q.1,bump o p d δ q.2)) ⁻¹' E ∩
    ({q | |q.2 (o+d)-q.2 o| ≤ A} ∩ {q | |q.2 (p+d)-q.2 p| ≤ A}))
  refine ((measurable_fst.prodMk ((bump_meas o p d δ).comp measurable_snd)) he).inter
    (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le
      (continuous_abs.measurable.comp ((increment_meas o d).comp measurable_snd)) measurable_const
  exact measurableSet_le
    (continuous_abs.measurable.comp ((increment_meas p d).comp measurable_snd)) measurable_const

omit [MeasurableSpace Ξ] in
theorem source_moves (ho : 0 ≤ o) (hp : o+d ≤ p)
    (δ A : ℝ) (E : Set (Ξ × Path)) :
    Moves d δ A (source o p d δ A E) E :=
  ⟨o,p,ho,hp,fun _ h => h.1,fun _ h => h.2⟩

theorem source_null (ho : 0 ≤ o) (hd : 0 < d) (hp : o+d ≤ p)
    (δ A : ℝ) {E : Set (Ξ × Path)} (he : NullMeasurableSet E (ν.prod wiener)) :
    NullMeasurableSet (source o p d δ A E) (ν.prod wiener) := by
  obtain ⟨D,hs,hm,heq⟩ := he.exists_measurable_superset_ae_eq
  obtain ⟨C,hc,hc',heq'⟩ := he.exists_measurable_subset_ae_eq
  let R := source o p d δ A (D \ C)
  have hr : (ν.prod wiener) R = 0 := by
    have hu : (ν.prod wiener).real (D \ C) = 0 := by
      rw [measureReal_congr (heq.diff heq'),Set.sdiff_self,measureReal_empty]
    have h : exp (-(2*|δ| * A + δ^2)/d) * (ν.prod wiener).real R ≤
        (ν.prod wiener).real (D \ C) :=
      translate_product ho hd hp (source_meas o p d δ A (hm.diff hc')).nullMeasurableSet
        (fun _ h => h.1) (fun _ h => h.2)
    rw [hu] at h
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    exact le_antisymm (nonpos_of_mul_nonpos_right h (exp_pos _)) measureReal_nonneg
  refine (source_meas o p d δ A hm).nullMeasurableSet.congr ?_
  filter_upwards [ae_iff.mpr (show (ν.prod wiener) {q | ¬q ∉ R} = 0 by simpa using hr)] with q hq
  exact ⟨fun h => ⟨hc (by by_contra hn; exact hq ⟨⟨h.1,hn⟩,h.2⟩),h.2⟩,
    fun h => ⟨hs h.1,h.2⟩⟩

end OracleCount.Penalised.Extreme.Fast.ScanSource
