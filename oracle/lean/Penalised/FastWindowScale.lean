module
public import Penalised.FastScale
import Mathlib.Tactic

/-! Exponentially many disjoint width-sized tests fit inside a negligible window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real Filter Topology

variable {w : ℕ → ℝ} {δ : ℝ}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)

theorem Dense.window_grid (hw : Dense w) (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ n in atTop, (⌈exp ((1-δ/2)*Λ n/2)⌉₊ : ℝ) * w n ≤ 1/(d n * Λ n ^ 7) := by
  let k := 4/δ
  have hk : 0 < k := by unfold k; positivity
  have hex := (Real.tendsto_exp_div_pow_atTop 7).comp (hw.gap_top.atTop_div_const hk)
  filter_upwards [hw.scales.identity,hw.gap_top.eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_gt_atTop 0),
    hex.eventually (eventually_ge_atTop (2*k^7))] with n h hl hd'₀ he
  have hL := zero_lt_one.trans_le hl
  let z := (1-δ/2)*Λ n/2
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (by linarith) hL.le) (by norm_num)
  have hc : (⌈exp z⌉₊ : ℝ) ≤ 2*exp z := by
    linarith [Nat.ceil_lt_add_one (exp_pos z).le,add_one_le_exp z]
  have he' : 2*(Λ n)^7 ≤ exp (Λ n/k) := by
    change 2*k^7 ≤ exp (Λ n/k)/(Λ n/k)^7 at he
    rw [le_div_iff₀ (by positivity : 0 < (Λ n/k)^7),mul_assoc,← mul_pow,
      mul_div_cancel₀ _ hk.ne'] at he
    exact he
  have hb : (⌈exp z⌉₊ : ℝ)*(Λ n)^7 ≤ exp (Λ n/2) := by
    calc
      _ ≤ 2*exp z*(Λ n)^7 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = exp z * (2*(Λ n)^7) := by ring
      _ ≤ exp z * exp (Λ n/k) := mul_le_mul_of_nonneg_left he' (exp_pos _).le
      _ = exp (Λ n/2) := by rw [← exp_add]; congr 1; unfold z k; field_simp; ring
  have hw' := h.1
  rw [le_div_iff₀ (by positivity : 0 < d n * Λ n ^ 7)]
  calc
    _ = d n * ((⌈exp z⌉₊ : ℝ)*(Λ n)^7) * w n := by unfold z; ring
    _ ≤ d n * exp (Λ n/2) * w n := by gcongr
    _ ≤ d n * exp (Λ n/2) * w n * (Λ n)^(1/3:ℝ) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl (by norm_num))
    _ = 1 := h.2.2

end OracleCount.Penalised.Extreme.Fast
