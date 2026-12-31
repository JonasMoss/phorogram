module
public import WidthLog.Compare
import Mathlib.Tactic

/-! Bounds for the loss C(θ,p) per unit of length: what the price costs, what the noise costs,
and an upper bound with matching terms. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.WidthLog
open Penalised Penalised.Local

variable {θ p : ℝ}

theorem score_low : ∃ K : ℝ, 0 < K ∧ ∀ θ p : ℝ, 0 < θ → 0 ≤ p →
    0 < lossConstant θ p ∧
      5/18*(p*θ/√(lossConstant θ p)) ≤ H θ p 0+K*lossConstant θ p := by
  obtain ⟨K,hK,hc⟩ := slope_low
  have hs := bestUnitRisk_pos
  set s := bestUnitRisk
  refine ⟨9/2+K/√s^3,by positivity,fun θ p hθ hp => ?_⟩
  have h1 := sharp_loss θ hp
  rw [abs_of_pos hθ] at h1
  change s*_ ≤ _ at h1
  have hC : 0 < lossConstant θ p := lt_of_lt_of_le (by positivity) h1
  refine ⟨hC,?_⟩
  set C := lossConstant θ p
  let r := √C
  have hr : 0 < r := Real.sqrt_pos.mpr hC
  have hr2 : C = r^2 := (Real.sq_sqrt hC.le).symm
  have h2 : θ*√s^3 ≤ r^3 := by
    have g1 : √s*θ^(1/3:ℝ) ≤ r := by
      refine Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ h1)
      rw [mul_pow,Real.sq_sqrt hs.le,← Real.rpow_natCast,← Real.rpow_mul hθ.le]; norm_num
    have g2 := pow_le_pow_left₀ (by positivity) g1 3
    have g3 : (θ^(1/3:ℝ))^3 = θ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hθ.le]; norm_num
    rw [mul_pow,g3] at g2; linarith
  have h := hc θ p (3*r/θ) r hθ hp (by positivity) hr
  have e1 : 3*p/(2*(3*r/θ)) = 1/2*(p*θ/r) := by field_simp
  have e2 : (1+6*r/(3*r/θ*θ)+6*p/((3*r/θ)^3*θ^2))*C = 3*C+2/9*(p*θ/r) := by
    rw [hr2]; field_simp; ring
  have e3 : θ*r*(3*r/θ)/2 = 3/2*C := by rw [hr2]; field_simp
  rw [e1,e2,e3] at h
  have h3 : K*(θ/r) ≤ K/√s^3*C := by
    have hq : 0 < √s := Real.sqrt_pos.mpr hs
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),hr2,mul_assoc,div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [div_le_iff₀ hr]; linarith
  change 5/18*(p*θ/r) ≤ _
  linarith

/-- The price. -/
theorem price_cost : ∃ b : ℝ, 0 < b ∧ ∀ θ p : ℝ, 0 ≤ p →
    b*p^(2/3:ℝ)*|θ|^(2/3:ℝ) ≤ lossConstant θ p := by
  obtain ⟨K,hK,hc⟩ := score_low
  let t := 5/18/(K+4)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t^2,by positivity,fun θ p hp => ?_⟩
  rcases eq_or_ne θ 0 with h0|h0
  · rw [h0,abs_zero,Real.zero_rpow (by norm_num),mul_zero]; exact (lossConstant_bounds 0 hp).1
  rcases hp.eq_or_lt with h|hp0
  · rw [← h,Real.zero_rpow (by norm_num),mul_zero,zero_mul]; exact (lossConstant_bounds θ le_rfl).1
  rw [← lossConstant_abs]
  have hθ : 0 < |θ| := abs_pos.mpr h0
  generalize |θ| = θ at hθ ⊢
  obtain ⟨hC,h⟩ := hc θ p hθ hp
  have h1 := H_le hθ hp0
  have h2 := loss_bias θ hp
  set C := lossConstant θ p
  let r := √C
  have hr : 0 < r := Real.sqrt_pos.mpr hC
  have hr2 : r^2 = C := Real.sq_sqrt hC.le
  let v := (p*θ)^(1/3:ℝ)
  have hv : 0 < v := by unfold v; positivity
  have hv3 : v^3 = p*θ := by
    unfold v; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have hv2 : p^(2/3:ℝ)*θ^(2/3:ℝ) = v^2 := by
    unfold v; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      ← Real.mul_rpow hp hθ.le]; norm_num
  rw [hv2] at h1
  rw [mul_assoc,hv2]
  change 5/18*(p*θ/r) ≤ _ at h
  rw [← hv3,← mul_div_assoc,div_le_iff₀ hr] at h
  by_contra! hlt
  have hrt : r < t*v := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [hr2,mul_pow]; exact hlt
  have ht1 : t ≤ 1 := by
    unfold t; rw [div_le_one (by positivity)]; linarith
  have hrv : r ≤ v := hrt.le.trans (mul_le_of_le_one_left hv.le ht1)
  have h3 : H θ p 0+K*C ≤ (K+19/6)*v^2 := by
    have : C ≤ v^2 := by rw [← hr2]; exact pow_le_pow_left₀ hr.le hrv 2
    nlinarith [mul_le_mul_of_nonneg_left this hK.le]
  have h4 : 5/18*v^3 ≤ (K+19/6)*v^2*(t*v) :=
    h.trans ((mul_le_mul_of_nonneg_right h3 hr.le).trans (by gcongr))
  have h5 : (K+4)*t = 5/18 := by unfold t; field_simp
  have h6 : 0 < v^3*t := by positivity
  nlinarith

/-- The noise. No price removes it completely. -/
theorem noise_cost : ∃ b : ℝ, 0 < b ∧ ∀ θ p : ℝ, 0 ≤ p →
    b*Real.exp (-3*p) ≤ lossConstant θ p := by
  obtain ⟨K₁,hK₁,hc⟩ := score_low
  have hs := bestUnitRisk_pos
  let b := min (min 1 (1/(2*K₁))) bestUnitRisk
  have hb : 0 < b := by unfold b; positivity
  have b1 : b ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : b ≤ 1/(2*K₁) := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : b ≤ bestUnitRisk := min_le_right _ _
  refine ⟨b/200,by positivity,fun θ p hp => ?_⟩
  obtain ⟨K,hK,hKp,hm⟩ := horizon hp
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h0 : b/200*Real.exp (-3*p) ≤ b/K := by
    rw [le_div_iff₀ hK',show -3*p = -(3*p) by ring,Real.exp_neg]
    have := Real.exp_pos (3*p)
    calc
      _ ≤ b/200*(Real.exp (3*p))⁻¹*(200*Real.exp (3*p)) := by gcongr
      _ = b := by field_simp
  refine h0.trans ?_
  rcases eq_or_ne θ 0 with hθ|hθ
  · rw [hθ]
    have h1 := (H_le_mean 0 hp hK).trans (div_le_div_of_nonneg_right hm hK'.le)
    have h2 := flat_low hp
    have h3 : b/K ≤ 1/K := by gcongr
    rw [neg_div] at h1; linarith
  rw [← lossConstant_abs]
  have hθ : 0 < |θ| := abs_pos.mpr hθ
  generalize |θ| = θ at hθ ⊢
  rcases le_total (θ^2*K^3) 6 with h|h
  · have h1 := (H_le_mean θ hp hK).trans (div_le_div_of_nonneg_right
      ((mean_flat θ p K).trans (add_le_add_right hm _)) hK'.le)
    obtain ⟨hC,h2⟩ := hc θ p hθ hp
    have h3 : 0 ≤ 5/18*(p*θ/√(lossConstant θ p)) := by positivity
    have h4 : (θ^2*(K:ℝ)^3/12+-1)/K ≤ -(1/2)/K :=
      div_le_div_of_nonneg_right (by linarith) hK'.le
    have h5 : 1/2/K ≤ K₁*lossConstant θ p := by rw [neg_div] at h4; linarith
    have h6 : b/K ≤ 1/(2*K₁)/K := by gcongr
    refine h6.trans (le_of_mul_le_mul_left (le_of_eq_of_le ?_ h5) hK₁)
    field_simp
  · have h1 := sharp_loss θ hp
    rw [abs_of_pos hθ] at h1
    refine le_trans ?_ h1
    rw [div_le_iff₀ hK',mul_assoc]
    have h2 : 1 ≤ θ^(2/3:ℝ)*K := by
      have e : (θ^(2/3:ℝ)*K)^3 = θ^2*K^3 := by
        rw [mul_pow,← Real.rpow_natCast (θ^(2/3:ℝ)),← Real.rpow_mul hθ.le]; norm_num
      by_contra! hlt
      have := pow_le_one₀ (n := 3) (by positivity) hlt.le
      rw [e] at this; linarith
    exact b3.trans (le_mul_of_one_le_right hs.le h2)

/-- An upper bound with the same three terms. -/
theorem loss_up : ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∀ θ p : ℝ, 0 < p →
    lossConstant θ p ≤ θ^2/3+7/3*p^(2/3:ℝ)*|θ|^(2/3:ℝ)+K*Real.exp (-d*p) := by
  obtain ⟨d,K,hd,hK,h⟩ := tilted_low
  refine ⟨d,2*K,hd,by positivity,fun θ p hp => ?_⟩
  rw [← lossConstant_abs,← sq_abs θ]
  have hθ := abs_nonneg θ
  generalize |θ| = θ at hθ ⊢
  have h1 : -(K*Real.exp (-d*p)) ≤ H θ p (-1/2) := by
    refine ge_of_tendsto (mean_limit θ hp.le (by norm_num)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [h θ p hθ n]
  have h2 := loss_le θ hp.le
  rcases hθ.eq_or_lt with h0|h0
  · rw [← h0] at h1 h2 ⊢
    have := H_zero_le hp.le
    rw [Real.zero_rpow (by norm_num)]
    linarith
  · have := H_le h0 hp
    linarith

end OracleCount.WidthLog
