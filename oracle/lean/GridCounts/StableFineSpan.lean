module
public import GridCounts.StableFineRim
import Mathlib.Tactic

/-! # Absorbing all preceding starts in the endpoint bound

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The time margin is proportional to two to the power minus 172d. Its square root pays for both the run length and a height threshold growing as two to the power 2d.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem fine_margin {C K ε : ℝ} (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      let a := (2:ℝ)^(2*d)
      let s := C/2^(172*d)
      rimFactor*a*√s ≤ 1 ∧ ((longSpan (17*d):ℝ)+1)*(K*a*√s) ≤ ε := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [fine_length,hpow.eventually_ge_atTop (rimFactor*√C),
    hpow.eventually_ge_atTop (K*√C/ε)] with d hlen h₁ h₂
  intro a s
  have he : √s = √C / 2^(86*d) := by
    unfold s
    rw [sqrt_div hC.le,show 172*d = 86*d*2 by omega,pow_mul,sqrt_sq (by positivity)]
  have hl : ((longSpan (17*d):ℝ)+1) ≤ (2:ℝ)^(69*d) := by
    have hP : 1 ≤ (longSpan (17*d):ℝ) :=
      by exact_mod_cast (show 0 < longSpan (17*d) by unfold longSpan; positivity)
    have hQ : (longSpan (17*d):ℝ) ≤ slideSpan (17*d) := by
      unfold slideSpan
      push_cast
      exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) d])
    linarith only [hP,hQ,hlen]
  rw [he]
  unfold a
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_right_comm]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℝ)^(69*d)*(K*2^(2*d)*(√C/2^(86*d))) := by gcongr
    _ = K*√C/2^(15*d) := by
      rw [show 86*d = 69*d+2*d+15*d by omega,pow_add,pow_add]
      field_simp
    _ ≤ K*√C/2^d := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' hε).mp h₂)

theorem fine_interval {C t : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (d : ℕ) :
    1/((2:ℝ)^(173*d)*t^2) ≤ C/((2:ℝ)^(172*d)*t^2) := by
  gcongr <;> norm_num

end OracleCount.GridCone
