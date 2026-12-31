module
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # Scales for comparing clipped durations by visits

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
With cells of microscopic width T⁶, the endpoint and occupation losses
together are o(T⁴/t), even up to microscopic clipping width T¹⁰.
-/

open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_mass_scale_root (T₀ : ℝ) :
    ∀ᶠ B : ℝ in atTop, ∃ T ≥ T₀, B = T^8 := by
  have ht := tendsto_rpow_atTop (by norm_num : 0 < ((8:ℕ):ℝ)⁻¹)
  filter_upwards [ht.eventually_ge_atTop T₀,eventually_ge_atTop (0:ℝ)] with B hB hB₀
  exact ⟨_,hB,(Real.rpow_inv_natCast_pow hB₀ (by decide : 8 ≠ 0)).symm⟩

theorem visit_mass_scale {K H ε : ℝ} (hK : 0 < K) (hH : 0 < H) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t D d : ℝ, 0 < t → T^6/t^2 ≤ D → D ≤ 2*(T^6/t^2) →
      T^8/t^2 ≤ d → d ≤ T^10/t^2 → d ≤ 1 →
      6*D*(1+K/√(T^8/t^2)) + H/T^4/√D*(D+d) ≤ ε*√(T^8/t^2) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((12*(1+K)+3*H)/ε)]
    with T hT hB t D d ht hD hD' hd hd' hd₀
  have hT₀ := zero_lt_one.trans_le hT
  have hD₀ : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hd₁ : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hs : √(T^8/t^2) = T^4/t := by
    rw [show T^8/t^2 = (T^4/t)^2 by ring,Real.sqrt_sq (by positivity)]
  have hs' : T^3/t ≤ √D := by
    apply (Real.le_sqrt (by positivity) hD₀.le).mpr
    rw [div_pow,← pow_mul]
    exact hD
  have ht' : 1 ≤ t/T^4 := by
    have hj : T^4/t ≤ 1 := hs.symm.trans_le (Real.sqrt_le_one.mpr (hd.trans hd₀))
    exact (one_le_div (by positivity)).mpr ((div_le_one ht).mp hj)
  rw [hs]
  have h₁ : 1+K/(T^4/t) ≤ (1+K)*(t/T^4) := by
    rw [add_mul,one_mul,div_div_eq_mul_div,mul_div_assoc]
    exact add_le_add ht' le_rfl
  have h₂ : D+d ≤ 3*(T^10/t^2) := by
    have hp : T^6/t^2 ≤ T^10/t^2 :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hT (by decide)) (by positivity)
    linarith only [hD',hd',hp]
  refine (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hD' (by norm_num : (0:ℝ) ≤ 6)) h₁
      (by positivity) (by positivity))
    (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hs') h₂
      (by positivity) (by positivity))).trans ?_
  calc
    _ = (12*(1+K)*T^2 + 3*H*T^3)/t := by field_simp; ring
    _ ≤ ((12*(1+K)+3*H)*T^3)/t := by
      rw [add_mul _ (3*H)]
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by decide : 2 ≤ 3))
          (by positivity)) le_rfl) ht.le
    _ ≤ (ε*T*T^3)/t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((div_le_iff₀' hε).mp hB)
        (by positivity)) ht.le
    _ = ε*(T^4/t) := by ring

end OracleCount.GridCone
