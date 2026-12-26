module
public import Penalised.FastRawRestore
public import Penalised.FastEventGrid
import Mathlib.Tactic

/-! Average a comparison valid at every lattice phase. Each window contributes
its fraction of the tile, while an additive phase-independent error contributes
exactly once. Neither the coefficients nor the endpoint weights need a sign. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawAverage
open MeasureTheory Set Real

theorem affine {d c e : ℝ} {F G : ℝ → ℝ} (hd : 0 < d)
    (hF : IntegrableOn F (Ico 0 d)) (hG : IntegrableOn G (Ico 0 d))
    (h : ∀ s ∈ Ico 0 d, F s ≤ c * G s + e) :
    (∫ s in Ico 0 d, F s) / d ≤ c * ((∫ s in Ico 0 d, G s) / d) + e := by
  have hc : IntegrableOn (fun s => c * G s) (Ico 0 d) := hG.const_mul c
  have he : IntegrableOn (fun _ => e) (Ico 0 d) := integrable_const e
  calc
    _ ≤ (∫ s in Ico 0 d, c * G s + e) / d :=
      div_le_div_of_nonneg_right (setIntegral_mono_on hF (hc.add he) measurableSet_Ico h) hd.le
    _ = _ := by
      rw [integral_add hc he,integral_const_mul,setIntegral_const,volume_real_Ico_of_le hd.le,
        sub_zero,smul_eq_mul,add_div,mul_div_cancel_left₀ _ hd.ne',mul_div_assoc]

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {fit : (Fin n → ℝ) → Bins} {h τ w L M N c e : ℝ}
    {I J : Set ℝ} {v u : ℝ → ℝ} {mark mark' : Bool}
    (hf : EventMeas.Observable fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X))
    (hw : 0 < w) (hh : 0 < h) (ht : 0 < τ)
    (hg : Measurable v) (hb : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M)
    (hg' : Measurable u) (hb' : ∀ x ∈ Icc (0:ℝ) 1, |u x| ≤ N)
include hf hv hw hh ht hg hb hg' hb'

theorem bound (hm : MeasurableSet I) (hi : I ⊆ Ioo 0 τ)
    (hm' : MeasurableSet J) (hi' : J ⊆ Ioo 0 τ)
    (hs : ∀ s ∈ Ico 0 (h*τ), RawRestore.mass μ fit h τ s L I mark v ≤
      c * RawRestore.mass μ fit h τ s L J mark' u + e) :
    volume.real I / τ * (∫ X, RawWeight.total mark (h/L^6) v (fit X) ∂μ) ≤
      c * (volume.real J / τ * (∫ X, RawWeight.total mark' (h/L^6) u (fit X) ∂μ)) + e := by
  obtain ⟨hF,hI⟩ := RawRestore.integral_mass hf hv hw hh ht hg hb hm hi mark L
  obtain ⟨hG,hJ⟩ := RawRestore.integral_mass hf hv hw hh ht hg' hb' hm' hi' mark' L
  rw [← hI,← hJ]
  exact affine (mul_pos hh ht) hF hG hs

theorem grid_full (hL : 0 < L) (hm : 0 < ScanMargin.margin L)
    (hs : ∀ s ∈ Ico 0 (h*τ), RawRestore.mass μ fit h τ s L (EventGrid.grid τ L) mark v ≤
      c * RawRestore.mass μ fit h τ s L (Ioo 0 τ) mark' u + e) :
    volume.real (EventGrid.grid τ L) / τ * (∫ X, RawWeight.total mark (h/L^6) v (fit X) ∂μ) ≤
      c * (∫ X, RawWeight.total mark' (h/L^6) u (fit X) ∂μ) + e := by
  simpa only [volume_real_Ioo_of_le ht.le,sub_zero,div_self ht.ne',one_mul] using
    bound hf hv hw hh ht hg hb hg' hb' (EventApply.measurable L (EventGrid.origin τ L))
      (EventGrid.subset ht.le hL hm) measurableSet_Ioo Subset.rfl hs

theorem full_grid (hL : 0 < L) (hm : 0 < ScanMargin.margin L)
    (hs : ∀ s ∈ Ico 0 (h*τ), RawRestore.mass μ fit h τ s L (Ioo 0 τ) mark v ≤
      c * RawRestore.mass μ fit h τ s L (EventGrid.grid τ L) mark' u + e) :
    (∫ X, RawWeight.total mark (h/L^6) v (fit X) ∂μ) ≤
      c * (volume.real (EventGrid.grid τ L) / τ * (∫ X, RawWeight.total mark' (h/L^6) u (fit X) ∂μ)) + e := by
  simpa only [volume_real_Ioo_of_le ht.le,sub_zero,div_self ht.ne',one_mul] using
    bound hf hv hw hh ht hg hb hg' hb' measurableSet_Ioo Subset.rfl
      (EventApply.measurable L (EventGrid.origin τ L)) (EventGrid.subset ht.le hL hm) hs

end OracleCount.Penalised.Extreme.Fast.RawAverage
