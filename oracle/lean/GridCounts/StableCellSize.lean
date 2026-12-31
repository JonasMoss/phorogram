module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

/-! # Choosing the number of sites in a time cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For all sufficiently large d the square root of the cell size lies
between 2^d and (d+1) 2^d. These bounds suffice for both error terms.
-/

open Real Filter
namespace OracleCount.GridCone

public theorem cell_size {C K ε : ℝ} (hc : 0 < C) (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      let J := 4*d
      let m := 3*(2*J+2)
      let B : ℕ := 2^(2*d)
      let n := m*65537*B
      (n:ℝ) ≤ 2^J ∧ 5*C*n*K ≤ ε*2^J*√n ∧
        4*C*(3000*((J:ℝ)+1)^2*√n) ≤ (2:ℝ)^d*((d:ℝ)+1)^4 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (24*65537:ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (5*C*K/ε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (192000*C)] with d hd hk' hc'
  intro J m B n
  have hpow : (d:ℝ)+1 ≤ 2^d := by
    exact_mod_cast (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  have hm : (m:ℝ) = 24*d+6 := by unfold m J; push_cast; ring
  have hn : (n:ℝ) = (m:ℝ)*65537*((2:ℝ)^d)^2 := by
    unfold n B
    push_cast
    rw [Nat.mul_comm 2 d,pow_mul]
  have hlo : (2:ℝ)^d ≤ √n := by
    apply le_sqrt_of_sq_le
    rw [hn]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hd,hm])
  have hu : (n:ℝ) ≤ ((2:ℝ)^d*((d:ℝ)+1))^2 := by
    rw [hn,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hd,hm]) (by positivity)
  have hn' : (n:ℝ) ≤ 2^J := by
    refine hu.trans ((pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2:ℝ)^d)) 2).trans_eq ?_)
    rw [← pow_add,← pow_mul,show (d+d)*2 = J by unfold J; omega]
  refine ⟨hn',?_,?_⟩
  · have h : 5*C*K ≤ ε*√n := (div_le_iff₀' he).mp
      (hk'.trans (by linarith only [hpow,hlo]))
    calc
      _ = 5*C*K*(n:ℝ) := by ring
      _ ≤ 5*C*K*2^J := mul_le_mul_of_nonneg_left hn' (by positivity)
      _ ≤ ε*√n*2^J := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hj : (J:ℝ)+1 ≤ 4*((d:ℝ)+1) := by unfold J; push_cast; linarith
  have hs := sqrt_le_iff.mpr ⟨by positivity,hu⟩
  calc
    _ ≤ 4*C*(3000*(4*((d:ℝ)+1))^2*((2:ℝ)^d*((d:ℝ)+1))) := by gcongr
    _ = 192000*C*((2:ℝ)^d*((d:ℝ)+1)^3) := by ring
    _ ≤ ((d:ℝ)+1)*((2:ℝ)^d*((d:ℝ)+1)^3) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc']) (by positivity)
    _ = _ := by ring

end OracleCount.GridCone
