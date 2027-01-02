module

public import PseudoRegular.RareResidual
import Mathlib.Tactic

/-! # Rounding a packet width to the covering mesh -/
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- Rounding down the packet width costs at most a factor two on the chosen
scale. The increment tolerance uses the rounded width for its variance. -/
theorem rare_round {g : ℕ → ℝ} {δ x : ℝ} {i w d : ℕ} (hd : 0 < δ) (hx : 0 < x)
    (hx1 : x ≤ 1) (hw : 0 < w) (hp : 0 < d) (hr : RareGroup g δ i w d)
    (hlo : x^10 ≤ (↑(d*w):ℝ)*δ) (hhi : (↑(d*w):ℝ)*δ ≤ 1024*x^10)
    (L : ℕ) (hL : L = ⌈x^42/δ⌉₊) :
    let b := (d*w)/L*L
    0 < b ∧ (↑(L-1):ℝ) ≤ 2*b*x^32 ∧ ∀ k : ℕ, k < 6 →
      |(∑ l ∈ Finset.Ico (i+k*(d*w)) (i+(k+1)*(d*w)), g l) -
        (∑ l ∈ Finset.Ico i (i+d*w), g l)| ≤ 1000000*(Real.sqrt b*x^15) := by
  intro b
  have hL0 : 0 < L := by rw [hL]; exact Nat.ceil_pos.mpr (by positivity)
  have hLn : L ≤ d*w := by
    rw [hL,Nat.ceil_le,div_le_iff₀ hd]
    exact (pow_le_pow_of_le_one hx.le hx1 (show 10 ≤ 42 by decide)).trans hlo
  have hLb : L ≤ b := by
    simpa only [one_mul] using Nat.mul_le_mul_right L ((Nat.one_le_div_iff hL0).mpr hLn)
  have hnb : (↑(d*w):ℝ) ≤ 2*b := by
    have ht : d*w < b+L := Nat.lt_div_mul_add hL0
    exact_mod_cast (show d*w ≤ 2*b by omega)
  refine ⟨hL0.trans_le hLb,?_,fun k hk => ?_⟩
  · have hc := Nat.ceil_lt_add_one (show 0 ≤ x^42/δ by positivity)
    rw [← hL] at hc
    rw [Nat.cast_sub hL0,Nat.cast_one]
    refine le_trans (show (L : ℝ) - 1 ≤ x^42/δ by linarith) ?_
    rw [div_le_iff₀ hd,show x^42 = x^10*x^32 by ring]
    exact (mul_le_mul_of_nonneg_right hlo (show 0 ≤ x^32 by positivity)).trans
      (by rw [mul_right_comm]; gcongr)
  · refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      ((rare_residual hd hw hp hr k hk).trans ?_)
    refine le_trans (show 400 * (↑(d*w):ℝ) * ((↑(d*w):ℝ)*δ)^3 ≤
        400 * (2*b) * (1024*x^10)^3 by gcongr) ?_
    rw [mul_pow (1000000:ℝ), mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ (b:ℝ)*x^30 by positivity]

end OracleCount.PseudoRegular
