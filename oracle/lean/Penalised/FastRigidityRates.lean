module
public import Penalised.FastRigidityPhase
public import Penalised.FastRefreshPowers
import Mathlib.Tactic

/-! Rates for phase coherence, membership of the length class and the number of cuts per segment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityRates
open Real MeasureTheory Set Filter Topology ProbabilityTheory RigidityScale
open scoped Classical

def segments (p : ℝ) := ⌈p ^ ((1:ℝ)/60)⌉₊
def band (p : ℝ) := p ^ (-(1:ℝ)/200)
def span (p : ℝ) := (length p:ℝ) / segments p

theorem length_rate :
    ∀ᶠ p : ℝ in atTop, 400*303000*RigidityScale.threshold p^4 ≤ (length p:ℝ) := by
  filter_upwards [RefreshPowers.logs (400*303000*700^2) 2 (by norm_num : (0:ℝ)<5/3),
    eventually_ge_atTop (2:ℝ)] with p h hp
  rw [Real.rpow_two,show (5:ℝ)/3/5 = 1/3 by norm_num] at h
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,threshold_sq hp]
  exact le_trans (by linarith : _ ≤ p ^ ((1:ℝ)/3)) (Nat.le_ceil _)

theorem phase_rate {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℝ in atTop, 606000*RigidityScale.threshold p^4 ≤ (segments p:ℝ)*(δ*band p)^2 := by
  filter_upwards [RefreshPowers.logs (606000*700^2 / δ^2) 2 (by norm_num : (0:ℝ)<1/30),
    eventually_ge_atTop (2:ℝ)] with p h hp
  have hp' : 0 < p := by linarith
  rw [Real.rpow_two,show (1:ℝ)/30/5 = 1/60+(-1/200)*(↑(2:ℕ):ℝ) by norm_num,
    rpow_add hp',rpow_mul_natCast hp'.le,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,threshold_sq hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (p ^ ((1:ℝ)/60)))
    (sq_nonneg (δ*band p)))
  unfold band
  linarith only [h]

theorem segments_ge {p : ℝ} (hp : 1 ≤ p) : (1:ℝ) ≤ segments p :=
  (one_le_rpow hp (by norm_num : (0:ℝ) ≤ 1/60)).trans (Nat.le_ceil _)

theorem long : Tendsto span atTop atTop := by
  have h := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3-1/60)
  apply tendsto_atTop_mono' atTop _ (h.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with p hp
  have hp' : 0 < p := by linarith
  have h₁ := one_le_rpow hp (by norm_num : (0:ℝ) ≤ 1/60)
  have h₂ : (segments p:ℝ) < p^((1:ℝ)/60)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [rpow_sub hp',div_div,span]
  have hj : (0:ℝ) < segments p := by linarith [segments_ge hp]
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.le_ceil _) hj (by linarith)

end OracleCount.Penalised.Extreme.Fast.RigidityRates
