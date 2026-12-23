module

public import GridH1.RareChain
import Mathlib.Tactic

/-! # The arithmetic of a second pass of the chain

The first pass of the chain for the time in a small set D of measure μ gives the rate μ^β for β <
1/6. It bounds the variance of the tests at scale w by μ^(33/200) w. With this bound the same
Bernstein inequality gives the rate μ^(11/50), and 11/50 > 1/6. The jumps have to be at most
μ^(39/50). -/

open MeasureTheory Set Real OracleCount.Dyadic OracleCount.GridH1
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {L Q y μ ε V X w : ℝ}

/-- The bound for one list. -/
theorem boundary_second {B : ℝ} (hL : 1 ≤ L) (hB : L ≤ B) (hQ : 1 ≤ Q) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hw : 0 < w) (hw1 : w ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ L*w)
    (hεμ : ε ≤ μ^(39/50:ℝ)) (hV0 : 0 ≤ V) (hV : V ≤ μ) (hV' : V ≤ L*Q*w*μ^(33/200:ℝ))
    (hX0 : 0 ≤ X) (hX : X ≤ 40*B*(Q^(1/6:ℝ))^4*w^(-(2/3):ℝ)) :
    boundary ε (2*V+μ*w) X ≤ 44*L*B*Q^(5/6:ℝ)*(μ^(11/50:ℝ)*w^(1/6-33/200:ℝ)) := by
  have hQ0 : 0 < Q := by linarith
  have hq6 : (Q^(1/6:ℝ))^6 = Q := by rw [← rpow_mul_natCast hQ0.le]; norm_num
  have hq5 : (Q^(1/6:ℝ))^5 = Q^(5/6:ℝ) := by rw [← rpow_mul_natCast hQ0.le]; norm_num
  have hm2 : (μ^(11/50:ℝ))^2 = μ^(11/25:ℝ) := by rw [← rpow_mul_natCast hμ.le]; norm_num
  have hs2 : w^(67/100:ℝ) * w^(-(2/3):ℝ) = (w^(1/6-33/200:ℝ))^2 := by
    rw [← rpow_mul_natCast hw.le, ← rpow_add hw]; norm_num
  have hsplit {a : ℝ} (ha : 1 ≤ a) : (a*w)^(67/100:ℝ) ≤ a*w^(67/100:ℝ) := by
    rw [mul_rpow (by linarith) hw.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self' ha (by norm_num)) (rpow_nonneg hw.le _)
  have hLQ := one_le_mul_of_one_le_of_one_le hL hQ
  rw [← hq5]
  refine boundary_letters (p := w^(67/100:ℝ)) (e := w^(-(2/3):ℝ)) hL hB
    (one_le_rpow hQ (by norm_num)) (rpow_nonneg hμ.le _) (rpow_nonneg hw.le _)
    (rpow_le_one hw.le hw1 (by norm_num)) (rpow_nonneg hw.le _) (rpow_nonneg hw.le _) hs2 hX0 hX
    ?_ ?_
  · have h2 := le_rpow_mul (θ := 33/100) hε0 hεμ hε (by norm_num) (by norm_num)
    have h3 : (μ^(39/50:ℝ))^(33/100:ℝ) ≤ μ^(11/50:ℝ) := by
      rw [← rpow_mul hμ.le]; exact rpow_le_rpow_of_exponent_ge hμ hμ1 (by norm_num)
    rw [show (1:ℝ)-33/100 = 67/100 by norm_num] at h2
    exact h2.trans (mul_le_mul h3 (hsplit hL) (by positivity) (by positivity))
  · rw [hq6, hm2]
    have hr1 : μ^(33/200:ℝ) ≤ 1 := rpow_le_one hμ.le hμ1 (by norm_num)
    have h1 := le_rpow_mul (θ := 33/100) hV0 hV hV' (by norm_num) (by norm_num)
    rw [show (1:ℝ)-33/100 = 67/100 by norm_num, mul_rpow (by positivity) (by positivity)] at h1
    have h2 : V ≤ L*Q*(μ^(11/25:ℝ)*w^(67/100:ℝ)) := by
      have h3 : μ^(33/100:ℝ)*(μ^(33/200:ℝ))^(67/100:ℝ) ≤ μ^(11/25:ℝ) := by
        rw [← rpow_mul hμ.le, ← rpow_add hμ]
        exact rpow_le_rpow_of_exponent_ge hμ hμ1 (by norm_num)
      calc V ≤ (L*Q*w)^(67/100:ℝ)*(μ^(33/100:ℝ)*(μ^(33/200:ℝ))^(67/100:ℝ)) := by linarith
        _ ≤ (L*Q*w^(67/100:ℝ))*μ^(11/25:ℝ) :=
          mul_le_mul (hsplit hLQ) h3 (by positivity) (by positivity)
        _ = _ := by ring
    have h4 : μ*w ≤ μ^(11/25:ℝ)*w^(67/100:ℝ) :=
      mul_le_mul
        (by simpa using rpow_le_rpow_of_exponent_ge hμ hμ1 (show (11/25:ℝ) ≤ 1 by norm_num))
        (by simpa using rpow_le_rpow_of_exponent_ge hw hw1 (show (67/100:ℝ) ≤ 1 by norm_num))
        hw.le (by positivity)
    have h5 := mul_le_mul_of_nonneg_right hLQ
      (show 0 ≤ μ^(11/25:ℝ)*w^(67/100:ℝ) by positivity)
    linarith

/-- `rare_bernstein` with the better bound for the variance. -/
theorem second_bernstein {j k : ℕ} {D : ℝ} (hc : CellBudget L y Q j k) (hL : 1 ≤ L) (hy : 1 ≤ y)
    (hQ : 1 ≤ Q) (hD : 0 ≤ D) (hd : D ≤ L) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hε0 : 0 ≤ ε) (he : ε ≤ L*(1/2:ℝ)^j) (hεμ : ε ≤ μ^(39/50:ℝ)) (hV0 : 0 ≤ V)
    (hV : V ≤ μ) (hV' : V ≤ L*Q*(1/2:ℝ)^j*μ^(33/200:ℝ)) :
    boundary ε (2*V + μ*(1/2:ℝ)^j) (y + (D+2)*((k:ℝ)+1)*(y+j+1)) ≤
      44*L^3*y^2*Q^(5/6:ℝ)*μ^(11/50:ℝ)*((1+(j:ℝ))^3*((1/2:ℝ)^(1/6-33/200:ℝ))^j) := by
  have hQ0 : 0 < Q := by linarith
  have hw : (0:ℝ) < (1/2)^j := by positivity
  have hw1 : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hJ : 1 ≤ 1+(j:ℝ) := by simp
  have hr6 : (((1/2:ℝ)^j)^(1/6:ℝ))^6 = (1/2:ℝ)^j := by
    rw [← rpow_mul_natCast hw.le]; norm_num
  have hr4 : 1/(((1/2:ℝ)^j)^(1/6:ℝ))^4 = ((1/2:ℝ)^j)^(-(2/3):ℝ) := by
    rw [← rpow_mul_natCast hw.le, rpow_neg hw.le, one_div]; norm_num
  have hq := one_le_rpow hQ (show (0:ℝ) ≤ 1/6 by norm_num)
  have hlen := hc.length hL hy hq (rpow_pos_of_pos hw _) (rpow_le_one hw.le hw1 (by norm_num))
    (by rw [← rpow_mul_natCast hQ0.le]; norm_num) hr6
  rw [div_eq_mul_one_div, hr4] at hlen
  have hX := entropy_bound hL hy hJ hq
    (one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by norm_num)) hd (Nat.cast_nonneg k) hlen
  have hB : L ≤ L^2*y^2*(1+(j:ℝ))^3 := by
    have h0 : 0 < L := by linarith
    calc L ≤ L^2 := by nlinarith
      _ ≤ _ := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy))
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ))
  rw [show y + j + 1 = y + (1 + (j:ℝ)) by ring]
  have h0 : 0 ≤ y := by linarith
  refine (boundary_second hL hB hQ hμ hμ1 hw hw1 hε0 he hεμ hV0 hV hV' (by positivity)
    hX).trans_eq ?_
  have hpow : ((1/2:ℝ)^j)^(1/6-33/200:ℝ) = ((1/2:ℝ)^(1/6-33/200:ℝ))^j := by
    rw [← rpow_natCast_mul (by norm_num), ← rpow_mul_natCast (by norm_num), mul_comm]
  rw [hpow]
  ring

end OracleCount.Tolerance
