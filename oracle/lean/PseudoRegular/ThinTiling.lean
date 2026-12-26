module

public import PseudoRegular.ThinTail
public import PseudoRegular.ThinningRate
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d t N : ℝ}

/-- The integrated expected cost is within a uniform O(1/√d) of that
on blocks of length d, plus the contribution of the short final piece. -/
theorem thinRate_tiling_bound (h : IsBrownianReal W P) (r : Bool)
    (hd : 0 < d) (hn : d ≤ N) :
    |thinRate W P r N - thinRate W P r d| ≤
      7 * visitBound W P / √d +
      ((d^3/12 + 8) * (visitBound W P * √d) + d * thinRate W P r d) / N := by
  let m := ⌊N/d⌋₊
  let t := N - m*d
  have hm : 0 < m := Nat.floor_pos.mpr ((one_le_div hd).mpr hn)
  have hN := hd.trans_le hn
  have hl : m*d ≤ N := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hN.le hd.le))
  have hu : N < ((m : ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (N/d))
  have ht : 0 ≤ t := sub_nonneg.mpr hl
  have htd : t ≤ d := by unfold t; linarith
  have he : m*d+t = N := by unfold t; ring
  have hp := visitBound_nonneg W P
  have hp' := thinRate_nonneg h r hd
  have ht' := thinRate_tail h r (show 0 < m*d by positivity) ht
  rw [he] at ht'
  have h1 : |N*thinRate W P r N - (m*d)*thinRate W P r (m*d)| ≤
      (d^3/12+8)*(visitBound W P*√d) := by
    refine ht'.trans ?_
    gcongr
  have h2 : |(m*d)*thinRate W P r (m*d) - m*(d*thinRate W P r d)| ≤
      N * (7*visitBound W P/√d) := by
    refine (thinRate_multiple h r hd hm).trans ?_
    have hs : 0 < √d := Real.sqrt_pos.mpr hd
    have hc : 7*(m*(visitBound W P*√d)) = (m*d)*(7*visitBound W P/√d) := by
      rw [← mul_div_assoc,eq_div_iff hs.ne']
      linear_combination (7*(m:ℝ)*visitBound W P) * Real.sq_sqrt hd.le
    rw [hc]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have h3 : |m*(d*thinRate W P r d) - N*thinRate W P r d| ≤ d*thinRate W P r d := by
    rw [abs_sub_comm, ← mul_assoc, ← sub_mul,abs_of_nonneg (mul_nonneg ht hp')]
    exact mul_le_mul_of_nonneg_right htd hp'
  apply le_of_mul_le_mul_left _ hN
  rw [mul_add,mul_div_cancel₀ _ hN.ne',← abs_of_pos hN] -- replace the left factor
  rw [← abs_mul,abs_of_pos hN,mul_sub]
  refine (abs_sub_le _ ((m*d)*thinRate W P r (m*d)) _).trans ?_
  apply (add_le_add h1 ((abs_sub_le _ (m*(d*thinRate W P r d)) _).trans
    (add_le_add h2 h3))).trans
  exact le_of_eq (by ring)

theorem thinRate_tiling (h : IsBrownianReal W P) (r : Bool) :
    ∃ C, TilingEstimate (thinRate W P r) C := by
  refine ⟨7 * visitBound W P,fun d hd => ⟨(d^3/12 + 8) * (visitBound W P * √d) +
    d * thinRate W P r d,?_⟩⟩
  filter_upwards [eventually_ge_atTop d] with N hn
  exact thinRate_tiling_bound h r (zero_lt_one.trans_le hd) hn

end OracleCount.PseudoRegular
