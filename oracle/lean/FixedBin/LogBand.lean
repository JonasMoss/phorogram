module

public import FixedBin.Events
import Mathlib.Tactic

/-! Passing from sharp rates to the log exponents of oracle/note/fixed-bin/README.md,
“Different orders at the winning cut”, equation (3). -/

open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- Real-valued convention for the log error. The value at an exact hit is
irrelevant on the high-probability bands, which force positive error. -/
def exponent (n : ℕ) (e : ℝ) := Real.log (1/e) / Real.log n

def rho (s : ℝ) := if s = first then (1/7 : ℝ) else 1/3

/-- Fixed band constants change the log exponent by arbitrarily little,
uniformly in the winning cut. -/
theorem log_band {c C δ : ℝ} (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s = first ∨ s = second → ∀ e : ℝ,
      c * radius n s ≤ e → e ≤ C * radius n s → 0 < e ∧ |exponent n e - rho s| < δ := by
  have hl : Tendsto (fun n : ℕ => δ * log n) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hd
  filter_upwards [eventually_gt_atTop 1, hl.eventually (eventually_gt_atTop (log C)),
    hl.eventually (eventually_gt_atTop (-log c))] with n hn hu hv s hs e he he'
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hp := log_pos hn'
  have hr : 0 < radius n s := scale_pos hn.le _
  have hlog : log (radius n s) = -rho s * log n := by
    rw [radius, scale, log_rpow (by positivity)]
    rcases hs with rfl | rfl <;> norm_num [order, rho, first, second]
  have hpos := (mul_pos hc hr).trans_le he
  have hlo := log_le_log (mul_pos hc hr) he
  have hhi := log_le_log hpos he'
  rw [log_mul hc.ne' hr.ne', hlog] at hlo
  rw [log_mul hC.ne' hr.ne', hlog] at hhi
  refine ⟨hpos, ?_⟩
  rw [exponent, one_div, log_inv, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [hu, hv, hlo, hhi]

end OracleCount.FixedBin
