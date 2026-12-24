module
public import HaarRisk.GaussianClock
public import HaarRisk.WindowMax
public import HaarRisk.WindowBound
import Mathlib.Tactic

/-! Maximal bounds for the centered Gaussian primitive with covariance
A(min s t). For white noise with amplitude v the clock runs at rate v². -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
  {A : ℝ → ℝ} {s : ℝ}

theorem GaussianClock.control (h : GaussianClock μ X A) : WindowControl μ X A := by
  constructor
  · intro l _ r _ hlr
    rw [← sub_nonneg,← h.second hlr]
    exact integral_nonneg fun _ => sq_nonneg _
  intro l r _ hlr _ S hS
  obtain ⟨M,_,hi,hb,he⟩ := window_max (X := X) (μ := μ) hlr
    (fun t _ => h.measurable t) (fun t _ => h.integrable_sq l t)
    (fun _ ht => h.ort ht) S hS
  rw [h.second hlr] at he
  exact ⟨M,hi,hb,he⟩

theorem gaussian_maximal (h : GaussianClock μ X A) (P : Bins) (hs : 0 < s) :
    NoiseBound μ X P s (2*s) (48/s*(A 1-A 0)) :=
  h.control.band P hs

theorem gaussian_maximal_above (h : GaussianClock μ X A) (P : Bins) (hs : 0 < s) :
    NoiseBound μ X P s 1 (96/s*(A 1-A 0)) :=
  h.control.above P hs

end OracleCount.HaarRisk
