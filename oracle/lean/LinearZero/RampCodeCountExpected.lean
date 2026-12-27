module

public import LinearZero.RampCodeCountRound

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Count
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}



open MeasureTheory GapIntegral FreeCuts
open scoped ENNReal

/-- Only the maximum operand width still needs a uniform bound. -/
theorem expected_of_width (hn : 0 < n) {K : ℕ}
    (width : ∀ j (w : Fin n → ℕ), (∀ i, w i < 2^bits n j) →
      (tape (program hn j w)).width ≤ K*(span n j)^2)
    {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, arithmetic hn X ∂sampleLaw p n) ≤
      ↑(factorBits 1000 K) * (↑(allowance n 0) + ENNReal.ofReal
        (((roundLimit n * 3^10:ℕ):ℝ) * ((base n:ℝ)+1+J)^10 * (J+moment 10))) := by
  refine expected_arithmetic hn ?_ hp hM hden hJ
  intro j w hw
  simp only [fitsBudget,decide_eq_true_eq]
  exact ⟨instruction_bound hn j w,width j w hw⟩

end Count
end LinearZero.GridPath.Meter.Serial.Code
