module
public import Penalised.Scaling
public import Penalised.Noise
import Mathlib.Tactic

/-! The expected risk rate for approximate penalised least-squares fits on a known support. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {f : ℝ → ℝ} {c : ℝ} {w : ℕ → ℝ}

theorem h1_noise (hf : H1Density f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ t : ℝ, 0 < t → t ≤ ε → 1 ≤ n*t → NoiseControl (ext f) A n t := by
  obtain ⟨A,hA,ε,he,h⟩ := noise_bound hf.dens
  refine ⟨A,hA,ε,he,fun n hn t ht he' ht' => ?_⟩
  obtain ⟨K,hi,hm,hall,hi₂,hm₂⟩ := h n hn t ht he' ht'
  exact ⟨K,⟨hi,hm,hi₂,hm₂⟩,hall⟩

/-- A nonasymptotic MISE bound with the three contributions separated.
The constants A and ε depend only on the density. -/
theorem h1_mise_bound (hf : H1Density f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (t price δ : ℝ), 0 < t → t ≤ ε → 1 ≤ n*t → 0 ≤ price →
      ∀ (fit : (Fin n → ℝ) → Bins),
      AEStronglyMeasurable (fun X => histLoss f X (fit X)) (iidLaw (densLaw f) n) →
      (∀ᵐ X ∂iidLaw (densLaw f) n, NearMax t δ (lsScore X price) (fit X)) →
      Integrable (fun X => histLoss f X (fit X)) (iidLaw (densLaw f) n) ∧
      (∫ X, histLoss f X (fit X) ∂iidLaw (densLaw f) n) ≤
        8*t^2*h1Energy f + 2*(A+price)/(n*t) + 2*δ/n := by
  obtain ⟨A,hA,ε,he,h⟩ := h1_noise hf
  refine ⟨A,hA,ε,he,fun n hn t price δ ht ht' hnt hp fit hm hfit => ?_⟩
  have hR := comparison_bound hf (by omega) ht hp zero_le_one
    (h n hn t ht ht' hnt) hm hfit
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi := hR.int
  change Integrable (fun X => 1 * histLoss f X (fit X)) _ at hi
  have hu := hR.mean
  simp only [scaledLoss, one_mul] at hi hu
  refine ⟨hi, hu.trans (le_of_eq ?_)⟩
  field_simp
  ring

/-- Uniform in the fit, nonnegative price and score deficit subject to the
displayed budget. The sample size from which the bounds hold may depend on w. -/
theorem h1_expected_rate (hf : H1Density f) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (price δ : ℝ), 0 ≤ price → 0 ≤ δ → price + w n * δ ≤ T →
      ∀ (fit : (Fin n → ℝ) → Bins),
      AEStronglyMeasurable (fun X => histLoss f X (fit X)) (iidLaw (densLaw f) n) →
      (∀ᵐ X ∂iidLaw (densLaw f) n, NearMax (w n) δ (lsScore X price) (fit X)) →
      RiskBounds (iidLaw (densLaw f) n) (scaledLoss f fit ((n:ℝ)^(2/3:ℝ))) M M := by
  obtain ⟨A,hA,ε,he,h⟩ := h1_noise hf
  let U := 8 * (2*c)^2 * h1Energy f + 2 * (2/c) * T
  have hE : 0 ≤ h1Energy f := energy_nonneg _
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨max (U + 2*(2/c)*A) (2*U^2 + 8*(2/c)^2*A), le_max_of_le_left (by positivity), ?_⟩
  filter_upwards [width_window hc he hw] with n hn
  obtain ⟨hn,ht,ht',hnt,hb,hv⟩ := hn
  intro price δ hp hd hcost fit hm hfit
  have hu : 8 * ((n:ℝ)^(2/3:ℝ) * w n ^ 2) * h1Energy f +
      2 * ((n:ℝ)^(2/3:ℝ) / (n*w n)) * (price + w n * δ) ≤ U := by
    unfold U
    gcongr
  have hR := comparison_bound hf (by omega) ht hp (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
    (h n hn _ ht ht' hnt) hm hfit
  apply hR.mono
  · apply le_max_of_le_left
    gcongr
  · apply le_max_of_le_right
    gcongr

end OracleCount.Penalised
