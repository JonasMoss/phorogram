module

public import Budget.PriceLower
public import Budget.PriceMean
public import Threshold.PinCut
public import Threshold.PinPaste
import Mathlib.Tactic

/-! # The limit of the priced loss

The mean of the priced loss is G*(t) n^{1/3} up to o(n^{1/3}). The pinned block sums concentrate
at numbers c n and are close to the priced loss. So the loss itself is close to the same limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure

variable {f : ℝ → ℝ} {t : ℝ}

theorem priceG_ext (f : ℝ → ℝ) (t : ℝ) :
    ∫ x in (0:ℝ)..1, priceD (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) t x = priceG f t := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  simp only [priceD, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]

/-- The limit of the means. -/
theorem priced_mean (h : H1Density f) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (∫ X, pricedLoss f t X ∂sampleLaw f n) / (n:ℝ)^(1/3:ℝ)) atTop
      (𝓝 (priceG f t)) := by
  have he (n : ℕ) : ∫ X, pricedLoss f t X ∂sampleLaw f n =
      ∫ X, pricedLoss (ext f) t X ∂iidLaw (densLaw (ext f)) n := by
    rw [h.law_ext]; simp only [pricedLoss_ext]
  simp only [he, ← priceG_ext]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [priced_upper ht h.dens (half_pos hε), priced_lower ht h.dens (half_pos hε)]
    with n h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The priced loss is close to a sequence of numbers. -/
theorem priced_near (h : H1Density f) (ht : 0 ≤ t) : ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε →
    Sure f fun n X => |pricedLoss f t X - c n| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨c, hc⟩ := Threshold.pin_concentrate h ht
  obtain ⟨r, hr, hcut⟩ := Threshold.pin_cut h ht
  refine ⟨c, fun ε hε => ((hc (ε/2) (half_pos hε)).and (AlmostSure.reg_sample h)).mono ?_⟩
  filter_upwards [hcut, hr.eventually_le_const (half_pos hε), eventually_gt_atTop 0]
    with n h1 h2 hn X ⟨h3, h4⟩
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [div_le_iff₀ hT] at h2
  have h5 := Threshold.pin_paste h t hn X fun B hB => pricedLoss_le f ht X hB
  have h6 : ∑ J ∈ Finset.range (blockNum n), Threshold.pinBlock f t n J (draw n X) -
      r n ≤ pricedLoss f t X := le_ciInf fun B => by linarith [h1 X h4 B.1 B.2]
  have h7 := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith [h7.1, h7.2]

/-- A statistic close to c n, with the limit g for its scaled mean, is close to g n^{1/3}. -/
theorem sure_of_mean {Z : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {c m : ℕ → ℝ} {G : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Sure f fun n X => |Z n X - c n| ≤ ε * (n:ℝ)^(1/3:ℝ))
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |m n - c n| ≤ ε * (n:ℝ)^(1/3:ℝ))
    (hG : Tendsto (fun n : ℕ => m n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 G)) {ε : ℝ} (hε : 0 < ε) :
    Sure f fun n X => |Z n X - G * (n:ℝ)^(1/3:ℝ)| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  have hε3 : 0 < ε/3 := by positivity
  refine (hc _ hε3).mono ?_
  filter_upwards [hm _ hε3, Metric.tendsto_nhds.mp hG _ hε3, eventually_gt_atTop 0]
    with n h1 h2 hn X h3
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have h4 : |m n - G * (n:ℝ)^(1/3:ℝ)| ≤ ε/3 * (n:ℝ)^(1/3:ℝ) := by
    rw [Real.dist_eq] at h2
    have h5 : m n - G * (n:ℝ)^(1/3:ℝ) = (m n / (n:ℝ)^(1/3:ℝ) - G) * (n:ℝ)^(1/3:ℝ) := by
      field_simp
    rw [h5, abs_mul, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_right h2.le hT.le
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

theorem pricedLoss_meas (h : H1Density f) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    Measurable (pricedLoss (n := n) f t) := by
  have h1 := measurable_pricedLoss (n := n) h.dens.cont hn ht
  rwa [show pricedLoss (n := n) (ext f) t = pricedLoss f t from
    funext fun X => pricedLoss_ext f t X] at h1

/-- **The priced limit**, in mean and outside events of probability O(n^{-2}). -/
theorem priced_tendsto (h : H1Density f) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (∫ X, pricedLoss f t X ∂GeneralPilot.sampleLaw f n) /
      (n:ℝ)^(1/3:ℝ)) atTop (𝓝 (priceG f t)) ∧
    ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |pricedLoss f t X - priceG f t * (n:ℝ)^(1/3:ℝ)| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  refine ⟨priced_mean h ht, fun ε hε => ?_⟩
  obtain ⟨c, hc⟩ := priced_near h ht
  obtain ⟨D, hD0, hD⟩ := pricedLoss_bdd h ht
  refine sure_of_mean hc (fun δ hδ => ?_) (priced_mean h ht) hε
  filter_upwards [mean_of_sure h hD0 (fun n hn => pricedLoss_meas h ht hn)
    (fun n X => pricedLoss_nonneg f ht X) hD (half_pos hδ) (hc _ (half_pos hδ))] with n h1
  linarith

end OracleCount.Budget
