module
public import GridCounts.LongBin
public import GridCounts.LongNoise
public import GridCounts.LongScale
import Mathlib.Tactic

/-! # The sample long-bin estimate

For oracle/notes/ratio-one-general.md, §2. For each grid offset the
exceptional set is chosen before the steep intervals, pilot, endpoints
and minimizers. A single fixed tolerance on an interior strip suffices.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem LongPilot.relax {M ρ r : ℝ} {f q : ℝ → ℝ} (h : LongPilot f q M ρ) (hr : ρ ≤ r) :
    LongPilot f q M r := by
  have hi := h.interior
  have hsub := Ioo_subset_Ioo hr (sub_le_sub_left hr 1)
  exact ⟨h.globalBound,hi.nonneg.trans hr,
    hi.cont.mono (Icc_subset_Icc hr (sub_le_sub_left hr 1)),hi.diff.mono hsub,
    fun t ht => (hi.bound t (hsub ht)).trans hr⟩

theorem sample_long_bins {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T G) {M δ ζ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ζ/2 ∧ ρ ≤ δ/(2*10^27) ∧ ∀ {η : ℝ}, 0 < η →
      ∀ᶠ n in atTop, ∀ a : ℝ, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
        (iidLaw (densLaw f) n).real bad ≤ η ∧ ∀ z ∉ bad,
          NoLongBins a (1/G n) (log (n:ℝ)/T n) δ ζ M ρ (observedMass n (draw n z)) f := by
  obtain ⟨r,hr,hrζ,_,hb⟩ := long_bin_bound hM hδ hζ
  refine ⟨min r (δ/(2*10^27)),by positivity,(min_le_left _ _).trans hrζ,min_le_right _ _,?_⟩
  intro η hη
  filter_upwards [h.long_width hr,sample_long_noise hf hp h
    (by positivity : 0 < δ/16) hη] with n hw hnoise
  intro a
  obtain ⟨bad,hbad,hm,he⟩ := hnoise a
  refine ⟨bad,hbad,hm,?_⟩
  intro z hz q x j hq
  exact hb hw.1 hw.2.1 hw.2.2.1 hf (he z hz) (hq.relax (min_le_left _ _))

end OracleCount.GridCone
