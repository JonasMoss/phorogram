module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A common first moment bound controls the weighted total error over clock windows.
The windows need not be independent. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem clock_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {E : Fin k → Ω → ℝ} {w ε η : ℝ} (hw : 0 < w) (hk : w*k ≤ 1)
    (he : 0 < ε) (hη : 0 < η)
    (hi : ∀ i, Integrable (E i) μ ∧ (∫ ω, E i ω ∂μ) ≤ ε*η)
    (hn : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ E i ω) :
    μ.real {ω | ε < w * ∑ i, E i ω} ≤ η := by
  have hI : Integrable (fun ω => w * ∑ i, E i ω) μ :=
    (integrable_finsetSum _ (fun i _ => (hi i).1)).const_mul w
  have hN : 0 ≤ᵐ[μ] (fun ω => w * ∑ i, E i ω) :=
    hn.mono fun ω h => mul_nonneg hw.le (Finset.sum_nonneg fun i _ => h i)
  refine (measureReal_mono (fun _ h => le_of_lt h)
    (hI.measure_ge_lt_top he).ne).trans ?_
  apply (mul_le_mul_iff_right₀ he).mp
  apply (mul_meas_ge_le_integral_of_nonneg hN hI ε).trans
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).1)]
  calc
    _ ≤ w * ∑ _i : Fin k, ε*η :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hi i).2) hw.le
    _ = w*k * (ε*η) := by simp [mul_assoc]
    _ ≤ ε*η := mul_le_of_le_one_left (by positivity) hk

end OracleCount.Penalised.Local
