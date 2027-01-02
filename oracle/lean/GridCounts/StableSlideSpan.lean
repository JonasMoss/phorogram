module
public import GridCounts.StableLongScale
import Mathlib.Tactic

/-! # Absorbing the run length in the slide estimate

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After canceling the dyadic factor in the run length, the remaining
fourth power divided by 2^d tends to zero.
-/

open Filter
namespace OracleCount.GridCone

public theorem slide_span {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (longSpan d:ℝ)*K/2^(5*d) ≤ ε := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (by positivity : 0 < ε/(625*K)))] with d hd h
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hl : 4*(d:ℝ)+1 ≤ 5*d := by linarith only [hd']
  unfold longSpan
  push_cast
  calc
    _ ≤ (2:ℝ)^(4*d)*(5*d)^4*K/2^(5*d) := by gcongr
    _ = (d:ℝ)^4/2^d*(625*K) := by
      rw [show 5*d = 4*d+d by omega,pow_add]
      field_simp
      ring
    _ ≤ ε := (le_div_iff₀ (by positivity)).mp h

end OracleCount.GridCone
