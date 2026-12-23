module

public import SharpRisk.Main
public import GeneralPilot.Spline

/-! # The sharp risk of histograms fitted to an estimate

The limit of the oracle risk is now a theorem, so the results of `GeneralPilot` give the sharp
constant for every accurate pilot, and for one rule computed from the sample alone. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f : ℝ → ℝ} {τ : ℕ → ℝ} {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

/-- A histogram within τ of the best fit to a pilot with risk o(n^{-2/3}) has the sharp risk of the
oracle. The pilot may use the same sample. -/
theorem pilot_sharp_risk (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hg : PilotRisk f g) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hB : ∀ n, ∀ᵐ X ∂sampleLaw f n, PilotNear (g n X) X (B n X) (τ n))
    (hm : ∀ n, AEStronglyMeasurable (fun X => histLoss f X (B n X)) (sampleLaw f n)) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) :=
  ⟨(compact_excess h hg h0 hτ hB hm).1, compact_risk_of_oracle h hg h0 hτ hB hm (oracle_tendsto h)⟩

/-- **One rule, computed from the sample alone, has the sharp risk of the oracle for every density
in H¹[0,1].** A linear spline is chosen by cross-validation, and the histogram is fitted to it with
the same sample. It has O(n^{2/3}) occupied bins on average. -/
theorem data_driven_sharp : ∃ C : ℝ, 0 < C ∧
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n j, MeasurableSet {X | s n X = j}) ∧ (∀ n, CountableRule (B n)) ∧
      (∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) ∧
      (∀ n, 1 ≤ n → ∀ X, PilotNear (cvSpline n (s n) X) X (B n X) ((n:ℝ)^(-3:ℝ))) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
          (𝓝 (C * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
          (𝓝 (C * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
          Integrable (fun X => (occupied X (B n X) : ℝ)) (sampleLaw f n) ∧
          (∫ X, (occupied X (B n X) : ℝ) ∂sampleLaw f n) ≤ K * (n:ℝ)^(2/3:ℝ) := by
  obtain ⟨s, B, hs, hR, -, hcv, hB, H⟩ := data_driven_histogram
  refine ⟨sharpC, sharpC_pos, s, B, hs, hR, hcv, hB, fun f h => ?_⟩
  obtain ⟨-, -, hl, hi, hK⟩ := H f h
  refine ⟨hi.mono fun n hn => hn.1, ?_, oracle_tendsto h, hK⟩
  have h1 := hl.add (oracle_tendsto h)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hi] with n hn
  rw [integral_sub hn.1 hn.2]; ring

end OracleCount.SharpRisk
