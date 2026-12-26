module
public import Penalised.BrownianPeak
import Mathlib.Tactic

/-! Uniform bounds on tilt quotients and the Brownian loss profile. -/
open MeasureTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def slopeCap (θ p : ℝ) := 4*(θ^2/6+p+3600*V)

theorem slopeCap_nonneg (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ slopeCap θ p := by
  unfold slopeCap
  have := V_nonneg
  positivity

theorem H_mono (θ : ℝ) {p a b : ℝ} (hp : 0 ≤ p)
    (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (hab : a ≤ b) : H θ p a ≤ H θ p b := by
  apply le_of_tendsto_of_tendsto (mean_limit θ hp ha) (mean_limit θ hp hb)
  filter_upwards with n
  exact div_le_div_of_nonneg_right
    (integral_mono (value_int θ hp ha n) (value_int θ hp hb n)
      (fun W => value_mono θ p n W hab)) (Nat.cast_nonneg n)

theorem H_change (θ : ℝ) {p a b : ℝ} (hp : 0 ≤ p)
    (ha : |a| ≤ 1/4) (hb : |b| ≤ 1/4) :
    H θ p a - H θ p b ≤ |a-b| * slopeCap θ p := by
  have ha' : |a| ≤ 1/2 := by linarith
  have hb' : |b| ≤ 1/2 := by linarith
  have hm : |(-1/2:ℝ)| ≤ 1/2 := by norm_num
  have hu : |(1/2:ℝ)| ≤ 1/2 := by norm_num
  refine le_trans (b := |a-b| * (4 * (H θ p (1/2) - H θ p (-1/2)))) ?_
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  · apply le_of_tendsto_of_tendsto ((mean_limit θ hp ha').sub (mean_limit θ hp hb'))
      ((((mean_limit θ hp hu).sub (mean_limit θ hp hm)).const_mul 4).const_mul |a-b|)
    filter_upwards with n
    have i := value_int θ hp ha' n
    have j := value_int θ hp hb' n
    have k := value_int θ hp hu n
    have l := value_int θ hp hm n
    have h := integral_mono (i.sub j) (((k.sub l).const_mul 4).const_mul |a-b|)
      (fun W => tilt_change θ p (a := a) (b := b) (by linarith [(abs_le.mp hb).1])
        (by linarith [(abs_le.mp hb).2]) n W)
    simp only [Pi.sub_apply] at h
    rw [integral_sub i j, integral_const_mul, integral_const_mul, integral_sub k l] at h
    simpa only [mean, sub_div, mul_div_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
  · unfold slopeCap
    linarith [(H_bounds θ hp hu).2, (H_bounds θ hp hm).1]

theorem H_slope_bound (θ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/4) :
    ‖(H θ p q - H θ p 0)/q‖ ≤ slopeCap θ p := by
  by_cases h : q = 0
  · simpa [h] using slopeCap_nonneg θ hp
  have hz : |(0:ℝ)| ≤ 1/4 := by norm_num
  have hu := H_change θ hp hq hz
  have hl := H_change θ hp hz hq
  simp only [sub_zero, zero_sub, abs_neg] at hu hl
  rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr h), mul_comm]
  exact abs_le.mpr ⟨by linarith, hu⟩

theorem lossConstant_bounds (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ lossConstant θ p ∧ lossConstant θ p ≤ slopeCap θ p := by
  have hd := (brownian_deriv θ hp).2
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have ht : Tendsto (fun q => (H θ p q - H θ p 0) / q) (𝓝[≠] 0)
      (𝓝 (lossConstant θ p)) := by
    simpa only [zero_add, smul_eq_mul, div_eq_inv_mul] using hd
  have hs : ∀ᶠ q : ℝ in 𝓝[≠] 0, |q| ≤ 1/4 :=
    ((continuous_abs.continuousAt.tendsto.eventually_lt_const
      (show |(0:ℝ)| < 1/4 by norm_num)).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [hs] with q hq
    have h : |q| ≤ 1/2 := by linarith
    have hz : |(0:ℝ)| ≤ 1/2 := by norm_num
    rcases le_total 0 q with hq'|hq'
    · exact div_nonneg (sub_nonneg.mpr (H_mono θ hp hz h hq')) hq'
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (H_mono θ hp h hz hq')) hq'
  · apply le_of_tendsto ht
    filter_upwards [hs] with q hq
    exact (le_abs_self _).trans (H_slope_bound θ hp hq)

end OracleCount.Penalised.Local
