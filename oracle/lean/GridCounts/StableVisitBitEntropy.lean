module
public import GridCounts.StableVisitFlipMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! # Entropy cost of a biased exchange bit

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the two exponential tilts with a common quadratic correction.
Their mean is at most one, including at the degenerate bit laws.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitBitLoss (p : ℝ) := p*log (2*p) + (1-p)*log (2*(1-p))

private theorem visit_bit_tilt {p : ℝ} (hp : 0 ≤ p) (s : ℝ) :
    p*(s+1) - exp s/2 ≤ p*log (2*p) := by
  rcases hp.eq_or_lt with rfl|h
  · simp
    positivity
  have ht : 0 < 2*p := by positivity
  have he := log_le_sub_one_of_pos (div_pos (exp_pos s) ht)
  rw [log_div (exp_pos s).ne' ht.ne',log_exp] at he
  have hc := (le_div_iff₀ ht).mp (le_sub_iff_add_le.mp he)
  linarith only [hc]

theorem visit_bit_loss {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (2*p-1)^2/2 ≤ visitBitLoss p := by
  let t := 2*p-1
  have hc : exp (t-t^2/2) + exp (-t-t^2/2) ≤ 2 := by
    rw [exp_sub t (t^2/2),exp_sub (-t) (t^2/2),← add_div,div_le_iff₀ (exp_pos _)]
    have h := cosh_le_exp_half_sq t
    rw [cosh_eq] at h
    linarith only [h]
  unfold visitBitLoss
  have hl := visit_bit_tilt hp (t-t^2/2)
  have hr := visit_bit_tilt (sub_nonneg.mpr hp') (-t-t^2/2)
  unfold t at hc hl hr
  linarith only [hc,hl,hr]

end OracleCount.GridCone
