module

public import Information.Threshold
import Mathlib.Tactic

/-! # Choosing a grid compatible with a growing rational dictionary

Cap the available denominator K at the integer part of the natural scale m.
Pick the largest dyadic multiple of K below m K^(1/4). The ratio G/m then
diverges while the forced-boundary error G/(m √K) tends to zero. -/

open Filter
open scoped Topology
noncomputable section
namespace OracleCount.HaarRisk
open Information

public theorem rational_scale {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) :
    ∃ G K : ℕ → ℕ, (∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ D n ∧
      (∃ a : ℕ, G n = 2^a * K n) ∧ G n ≤ n) ∧
      Tendsto (fun n => (G n:ℝ)/widthScale n) atTop atTop ∧
      Tendsto (fun n => (G n:ℝ)/Real.sqrt (K n)/widthScale n) atTop (𝓝 0) := by
  let K (n : ℕ) := min (D n) ⌊widthScale n⌋₊
  have hm : Tendsto widthScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hk : Tendsto K atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hD.eventually_ge_atTop k,
      (tendsto_nat_floor_atTop.comp hm).eventually_ge_atTop k] with n h₁ h₂
    exact le_min h₁ h₂
  let w := fun n => √(√(K n:ℝ))
  have hw : Tendsto w atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hk))
  let x := fun n => widthScale n * w n / K n
  choose a hlo hhi using fun n => exists_nat_pow_near (le_max_left (1:ℝ) (x n)) one_lt_two
  let G := fun n => 2^(a n) * K n
  have bound : ∀ᶠ n in atTop, 2 ≤ K n ∧ G n ≤ n ∧
      w n / 2 ≤ (G n:ℝ)/widthScale n ∧ (G n:ℝ)/√(K n:ℝ)/widthScale n ≤ (w n)⁻¹ := by
    filter_upwards [hk.eventually_ge_atTop 2,hm.eventually_ge_atTop 1] with n hk₂ hm₁
    have hk₁ : 1 ≤ (K n:ℝ) := by exact_mod_cast (show 1 ≤ K n by omega)
    have hm₀ : 0 < widthScale n := by linarith
    have hk₀ : 0 < (K n:ℝ) := by linarith
    have hkm : (K n:ℝ) ≤ widthScale n :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hm₀.le)
    have hw₁ : 1 ≤ w n := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hk₁)
    have hw₀ : 0 < w n := by linarith
    have hw₂ : (w n)^2 = √(K n:ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hwm : w n ≤ widthScale n := by
      have hs : √(K n:ℝ) ≤ (K n:ℝ) := by
        nlinarith [Real.sq_sqrt hk₀.le,Real.one_le_sqrt.mpr hk₁]
      nlinarith
    have hx : 1 ≤ x n := (one_le_div hk₀).mpr
      (hkm.trans (le_mul_of_one_le_right hm₀.le hw₁))
    have h₁ := hlo n
    have h₂ := hhi n
    rw [max_eq_right hx] at h₁ h₂
    have hG : (G n:ℝ) = (2:ℝ)^a n * K n := by unfold G; push_cast; rfl
    have hu : (G n:ℝ) ≤ widthScale n * w n := hG.trans_le ((le_div_iff₀ hk₀).mp h₁)
    refine ⟨hk₂,?_,?_,?_⟩
    · apply Nat.cast_le (α:=ℝ) |>.mp
      rw [← scale_cube n]
      exact hu.trans ((mul_le_mul_of_nonneg_left hwm hm₀.le).trans
        (by rw [← sq]; exact pow_le_pow_right₀ hm₁ (by decide)))
    · rw [le_div_iff₀ hm₀,hG]
      have h := (div_lt_iff₀ hk₀).mp h₂
      rw [pow_succ] at h
      linarith
    · rw [← hw₂]
      field_simp
      exact hu.trans_eq (mul_comm _ _)
  refine ⟨G,K,?_,tendsto_atTop_mono' atTop ?_ (hw.atTop_div_const two_pos),
    squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hw)⟩
  · filter_upwards [bound] with n h
    exact ⟨h.1,min_le_left _ _,⟨a n,rfl⟩,h.2.1⟩
  · filter_upwards [bound] with n h using h.2.2.1
  · filter_upwards [hm.eventually_ge_atTop 0] with n hn
    exact div_nonneg (by positivity) hn
  · filter_upwards [bound] with n h using h.2.2.2

end OracleCount.HaarRisk
