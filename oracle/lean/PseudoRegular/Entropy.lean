module

public import PseudoRegular.NetCover
import Mathlib.Tactic

/-! A binomial tilt gives subexponential net size even for very slowly
vanishing ratios of run budget to scale. -/
open Real Filter Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

def netSize (D k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (Nat.choose (D+1) j : ℝ)^3

theorem tilt (D j : ℕ) {L : ℝ} :
    (Nat.choose D j:ℝ) ≤ exp (j*L + D*exp (-L)) := by
  by_cases hj : j ≤ D
  · have hh : exp (-L)^j * (Nat.choose D j:ℝ) ≤ (exp (-L)+1)^D := by
      rw [add_pow]
      simpa using (Finset.single_le_sum (s := Finset.range (D+1))
        (f := fun i => exp (-L)^i * (1:ℝ)^(D-i) * D.choose i) (fun _ _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    have he := hh.trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) D)
    rw [← exp_natCast_mul,← exp_natCast_mul,mul_neg,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he
    rwa [exp_add]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj),Nat.cast_zero]
    exact (exp_pos _).le

theorem netSize_bound (D k : ℕ) {L : ℝ} (hl : 0 < L) :
    netSize D k ≤ exp ((1+3*L)*k + 3*((D:ℝ)+1)*exp (-L)) := by
  let b := (k:ℝ)*L + ((D:ℝ)+1)*exp (-L)
  have h1 : netSize D k ≤ ∑ _j ∈ Finset.range (k+1), exp b ^ 3 := by
    refine Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (Nat.cast_nonneg _) ((tilt (L := L) _ _).trans ?_) _
    apply exp_monotone
    unfold b
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hl.le) _
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h1
  refine (h1.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))).trans_eq ?_
  rw [← exp_natCast_mul,← exp_add]
  congr 1
  unfold b
  push_cast
  ring

theorem net_entropy {K D : ℕ → ℕ} (hk : Subcritical K) {C : ℝ} (hc : 0 < C)
    (hd : ∀ᶠ n in atTop, (D n:ℝ)+1 ≤ C*scale n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, netSize (D n) (K n) ≤ exp (ε*scale n) := by
  obtain ⟨L,hl,ht⟩ := ((eventually_gt_atTop 0).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (show 0 < ε/(6*C) by positivity))).exists
  have hlt := (lt_div_iff₀ (by positivity : 0 < 6*C)).mp ht
  filter_upwards [hd,eventually_gt_atTop 0,hk.2.eventually_lt_const
    (show 0 < ε/(2*(1+3*L)) by positivity)] with n hd' hn hk'
  refine (netSize_bound _ _ hl).trans (exp_monotone ?_)
  have hp := scale_pos hn
  have hv := (div_lt_div_iff₀ hp (by positivity : 0 < 2*(1+3*L))).mp hk'
  linarith only [hv,mul_lt_mul_of_pos_right hlt hp,mul_le_mul_of_nonneg_right hd' (exp_pos (-L)).le]

end OracleCount.PseudoRegular
