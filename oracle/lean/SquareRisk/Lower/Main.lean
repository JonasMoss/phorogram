module

public import SquareRisk.Lower.Factor

/-! # The lower bound for the best bins: the statement of the interface

`squareLower_of`: `SquareBlock` gives `SquareLower`. The bound is proved for `cut f`, which is 0
outside of [0,1], and nothing in the statement sees the difference. Zeros of f need no slope, since
the limit counts them as 0. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk Lower

/-- **The lower bound for the best bins**, from the limit of one block. -/
theorem squareLower_of (hB : SquareBlock) : SquareLower := by
  intro f h hs ε hε
  have hg := cut_dens h
  have hBg : BlockAt (cut f) := hB _ (cut_qdens h)
  let D := hs.meas.mk (RoughRisk.slope f)
  have hDe : RoughRisk.slope f =ᵐ[unitVol] D := hs.meas.ae_eq_mk
  have hr : roughRate f =ᵐ[unitVol] rateAt (cut f) D := by
    filter_upwards [hDe, cut_ae f] with x hx hc
    rw [roughRate, rateAt, hx, hc]
  have hL : roughLimit f = sharpC * ∫ x, rateAt (cut f) D x ∂unitVol := by
    rw [roughLimit, intervalIntegral.integral_of_le zero_le_one, ← integral_congr_ae hr]; rfl
  have hsD : ∀ᵐ x ∂unitVol, 0 < cut f x → SlopeAt (cut f) x (D x) := by
    filter_upwards [hs.at_pos, hDe, cut_ae f, ae_Ioo] with x h1 h2 h3 hx h4
    rw [cut_slopeAt hx, ← h2]
    exact h1 (h3 ▸ h4)
  simp only [hL, ← cut_law f, ← cut_loss f]
  set Λ := sharpC * ∫ x, rateAt (cut f) D x ∂unitVol
  have hΛ : 0 ≤ Λ := mul_nonneg sharpC_nonneg (integral_nonneg (rateAt_nonneg hg D))
  let e := min (1/3) (ε/(16*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 16*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(16*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [lower_factor hBg hg hs.meas.stronglyMeasurable_mk.measurable hsD
    (hs.int.congr hr) he (min_le_left _ _) (div_pos hε (by norm_num : (0:ℝ) < 39))] with n h1
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

end OracleCount.SquareRisk
