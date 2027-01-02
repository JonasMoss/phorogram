module

public import LinearZero.RampSerialOps

/-! # From bounded instruction traces to expected elementary data operations -/

open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace LinearZero.GridPath.Meter.Serial
open Adaptive GapIntegral FreeCuts

variable {n j C K : ℕ}

def factorBits (C K : ℕ) := C*110*K^3

/-- C bounds the number of instructions per normalized slot. K scales
the operand width. No restriction on the mix of instruction kinds. -/
theorem convert {l : List Request} {u z : ℕ} (hz : 0 < z) (hK : 0 < K)
    (hl : l.length ≤ u*C*z^4) (hf : ∀ r ∈ l, r.fits (K*z^2)) :
    (replay (K*z^2) l).out.map val = l.map Request.result ∧
    (replay (K*z^2) l).units ≤ factorBits C K * (u*z^10) := by
  obtain ⟨he,hu⟩ := replay_spec (by positivity) hf
  refine ⟨he,hu.trans ((Nat.mul_le_mul_right _ hl).trans_eq ?_)⟩
  unfold factorBits
  ring

noncomputable section

abbrev Log (n : ℕ) := ℕ → (Fin n → ℕ) → List Request

def inputs (L : Log n) (X : Fin n → ℝ) (j : ℕ) := L j (digits X (bits n j))

def conforms (hn : 0 < n) (L : Log n) (C K : ℕ) : Prop :=
  ∀ (X : Fin n → ℝ) (j : ℕ), X ∈ reached (solver (generate hn)) j →
    (inputs L X j).length ≤ (attempt hn j (digits X (bits n j))).units*C*(span n j)^4 ∧
    ∀ r ∈ inputs L X j, r.fits (K*(span n j)^2)

def bitTotal (hn : 0 < n) (L : Log n) (K : ℕ) (X : Fin n → ℝ) :=
  spent (solver (generate hn))
    (fun j => ↑(replay (K*(span n j)^2) (inputs L X j)).units) X

theorem bitTotal_le (hn : 0 < n) {L : Log n} (hK : 0 < K) (h : conforms hn L C K)
    (X : Fin n → ℝ) : bitTotal hn L K X ≤ ↑(factorBits C K) * total hn X := by
  have hfee (j : ℕ) (hr : X ∈ reached (solver (generate hn)) j) :
      ((replay (K*(span n j)^2) (inputs L X j)).units : ℝ≥0∞) ≤
        ↑(factorBits C K) * ↑(fee hn X j) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (convert (by unfold span; omega) hK (h X j hr).1 (h X j hr).2).2
  unfold bitTotal total spent charges
  rw [mul_add,← ENNReal.tsum_mul_left]
  refine add_le_add (hfee 0 ?_) (tsum_le_tsum fun j => ?_)
  · simp [reached]
  · by_cases hr : X ∈ reached (solver (generate hn)) (j+1)
    · simp only [Set.indicator_of_mem hr]
      exact hfee _ hr
    simp [hr]

/-- Conditional on operand widths and trace lengths, with no further
assumption on the bit cost of any of the nine instructions. -/
theorem expected_bits (hn : 0 < n) {L : Log n} (hK : 0 < K) (h : conforms hn L C K)
    {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, bitTotal hn L K X ∂sampleLaw p n) ≤
      ↑(factorBits C K) * (↑(allowance n 0) + ENNReal.ofReal
        (((roundLimit n * 3^10:ℕ):ℝ) * ((base n:ℝ)+1+J)^10 * (J+moment 10))) := by
  apply (lintegral_mono (bitTotal_le hn hK h)).trans
  rw [lintegral_const_mul _ (measurable_total hn)]
  exact mul_le_mul_right (expected_total hn hp hM hden hJ).1 _

end
end LinearZero.GridPath.Meter.Serial
