module
public import GridCounts.StableRampPrune
import Mathlib.Tactic

/-! # Room for exact matches at the rises

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The height scale absorbs the ramp bound. The shift count absorbs the run length as well as the two possible long starts at the first bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem sparse_rise_room {C A t : ℝ} {d : ℕ} (hC : 1 ≤ C) (hA : 0 < A) (ht : 0 < t)
    (hc : 8*C ≤ 2^d) (ha : A+4096 ≤ 2^d) :
    let B := (2:ℝ)^d
    let b := 1/((2:ℝ)^(173*d)*t^2)
    let ρ := C/((2:ℝ)^(172*d)*t^2)
    let F := (2:ℝ)^(8*(16*d))/t^2
    let z := 1/(B*t^2)
    2^(126*d)/t^2 + 2*z < F ∧ 4*ρ < F ∧ ρ+b+z ≤ (1/t^2)/2 ∧
      A/t^4+4096*(B^72/t^4) ≤ 2^(73*d)/t^4 := by
  intro B b ρ F z
  have hd : 1 ≤ d := by
    by_contra! h
    have : d = 0 := by omega
    rw [this,pow_zero] at hc
    linarith only [hc,hC]
  have hz : z ≤ 1/t^2/8 := by
    unfold z B
    rw [div_div,mul_comm _ (8:ℝ)]
    gcongr
    linarith only [hc,hC]
  have hr : ρ ≤ 1/t^2/8 := by
    have h : 8*C ≤ 2^(172*d) :=
      hc.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    unfold ρ
    field_simp
    linarith only [h]
  have hb : b ≤ ρ := fine_interval hC ht d
  have h₁ : (1:ℝ)/t^2 ≤ 2^(126*d)/t^2 :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  have h₂ : 2*((2:ℝ)^(126*d)/t^2) ≤ F := by
    unfold F
    rw [← mul_div_assoc,← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hw : 0 < 1/t^2 := by positivity
  refine ⟨by linarith only [hz,h₁,h₂,hw],by linarith only [hr,h₁,h₂,hw],
    by linarith only [hr,hb,hz,hw],?_⟩
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have h : A ≤ A*B^72 := le_mul_of_one_le_right hA.le (one_le_pow₀ hB)
  rw [← mul_div_assoc,← add_div,show 73*d = d+72*d by omega,pow_add,mul_comm (72:ℕ),pow_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change A + 4096*B^72 ≤ B*B^72
  linarith only [h,mul_le_mul_of_nonneg_right (show A+4096 ≤ B from ha) (by positivity : 0 ≤ B^72)]

theorem sparse_rise_budget {K ε L t : ℝ} {d : ℕ} (hK : 0 < K) (hε : 0 < ε) (hL : 1 ≤ L)
    (ht : 2^(70*d) ≤ t) (hspan : 4*(slideSpan (17*d):ℝ) ≤ 2^(69*d))
    (h : (K+2)/ε ≤ 2^d) :
    ((longSpan (17*d):ℝ)+1)*(K*L*t/2^(70*d)+2) ≤ ε*L*t := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hL' := zero_lt_one.trans_le hL
  have h₁ : (1:ℝ) ≤ L*t/2^(70*d) :=
    (one_le_div (by positivity)).mpr (ht.trans (le_mul_of_one_le_left ht'.le hL))
  have h₂ : (longSpan (17*d):ℝ)+1 ≤ 2^(69*d) := by
    have ha : (longSpan (17*d):ℝ) ≤ slideSpan (17*d) :=
      Nat.cast_le.mpr (longSpan_le_slideSpan _)
    have hb : 1 ≤ (longSpan (17*d):ℝ) := by
      exact_mod_cast (show 0 < longSpan (17*d) by unfold longSpan; positivity)
    linarith only [ha,hb,hspan]
  have hv : K*L*t/2^(70*d)+2 ≤ (K+2)*(L*t/2^(70*d)) := by
    rw [mul_assoc K, mul_div_assoc]
    linarith only [h₁]
  refine le_trans (mul_le_mul h₂ hv (by positivity) (by positivity)) ?_
  rw [show 70*d = d+69*d by omega,pow_add]
  field_simp
  linarith only [(div_le_iff₀ hε).mp h]

end OracleCount.GridCone
