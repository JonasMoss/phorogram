module
public import GridCounts.ConeSampleNatural
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Grid occupancy under the growth condition of Lemma 2

For oracle/notes/ratio-one-general.md, §1 and §3, Corollary 3.
The condition λ^(4/5) log λ = o(T) eventually gives G^4 ≤ n^3.
Thus the expected cell count for a density bounded below is much
larger than log n.
-/

open Real Filter Asymptotics
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem SampleRegime.long_many {T G : ℕ → ℝ} (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (C : ℝ) : ∀ᶠ n : ℕ in atTop, C*log (n:ℝ) ≤ (n:ℝ)/G n := by
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_left C
  filter_upwards [h.cube,h.root,h.size,(tendsto_log_atTop.comp h.fine).eventually_ge_atTop 1,
    hsmall.def zero_lt_one,hlog.def zero_lt_one] with n hn ht hg hl hs hc
  change 1 ≤ log (G n/T n) at hl
  rw [norm_of_nonneg ht.le,one_mul] at hs
  have hs' : (G n/T n)^((4:ℝ)/5) ≤ T n :=
    (le_mul_of_one_le_right (by positivity) hl).trans ((le_abs_self _).trans hs)
  have hpow := pow_le_pow_left₀ (by positivity) hs' 5
  rw [← rpow_mul_natCast (by positivity),show (4:ℝ)/5*↑(5:ℕ) = ↑(4:ℕ) by norm_num,
    rpow_natCast,div_pow,div_le_iff₀ (by positivity)] at hpow
  have hG : G n ^ 4 ≤ (n:ℝ)^3 := hpow.trans_eq (by rw [← hn]; ring)
  change ‖C*log (n:ℝ)‖ ≤ 1*‖(n:ℝ)^((1:ℝ)/4)‖ at hc
  rw [one_mul, norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^((1:ℝ)/4))] at hc
  refine ((le_abs_self _).trans hc).trans ((le_div_iff₀ hg).mpr ?_)
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.cast_nonneg n)
  rw [mul_pow,← rpow_mul_natCast (Nat.cast_nonneg _),show (1:ℝ)/4*↑(4:ℕ) = 1 by norm_num,
    rpow_one,pow_succ' (n:ℝ) 3]
  exact mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)

end OracleCount.GridCone
