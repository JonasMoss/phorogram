module

public import PseudoRegular.RunDeriv
public import PseudoRegular.Expected
public import Budget.LimitBudget
import Mathlib.Tactic

/-! Positive finite critical ratios allow arbitrary sequences of integer caps. -/
open Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {l : ℝ} {K : ℕ → ℕ}

def CriticalRatio (K : ℕ → ℕ) (l : ℝ) :=
  Tendsto (fun n => (K n:ℝ)/scale n) atTop (𝓝 l)

theorem CriticalRatio.pos (hk : CriticalRatio K l) (hl : 0 < l) : ∀ᶠ n in atTop, 0 < K n := by
  filter_upwards [hk.eventually_const_lt hl] with n hn
  exact Nat.pos_of_ne_zero fun e => by simp [e] at hn

end OracleCount.PseudoRegular
