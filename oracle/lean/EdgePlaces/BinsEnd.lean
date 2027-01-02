module

public import EdgePlaces.ConjEnd
public import EdgePlaces.Share
import Mathlib.Tactic

/-! # Many bins: `ends_limit` with p = 5

The limit loss with ν n^(1/3) bins is the least value of ∫ θ f ψ(ν ρ/θ), with ψ = `conj priceP`
(`bins_leastLoss`). If P(s) - P(0) is about c s^(5/6), then ψ is a curve with p = 5, so `ends_limit`
gives the loss for large ν (`bins_law_end`). `fifth_end` is the same for any such ψ. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight Budget PriceLimit
variable {f : ℝ → ℝ} {c ν : ℝ}

theorem bins_leastLoss (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hν : 0 < ν) :
    leastLoss f (conj priceP) ν = ENNReal.ofReal (budgetG f ν) := by
  obtain ⟨t, ht, hB, hmass⟩ := share_price h hne hν
  rw [hB, ← priceG_theta h]
  exact leastLoss_conj h priceP_concave priceP_mono (priceP_nonneg le_rfl) hν ht
    (price_int h ht.le) hmass

/-- A limit loss with the values of `leastLoss` for a curve with p = 5. -/
theorem fifth_end {ψ : ℝ → ℝ≥0∞} {G : ℝ → ℝ} {c : ℝ} (E : EndLaw ψ sharpC c 5) (h : H1Density f)
    (hG : ∀ ν, 0 < ν → 0 ≤ G ν ∧ leastLoss f ψ ν = ENNReal.ofReal (G ν)) :
    (edgeInt f 5 ≠ ⊤ → Tendsto (fun ν : ℝ => ν^5 * (G ν - Tolerance.oracleC f)) atTop
      (𝓝 (c * (edgeInt f 5).toReal^6))) ∧
    (edgeInt f 5 = ⊤ → Tendsto (fun ν : ℝ => ν^5 * (G ν - Tolerance.oracleC f)) atTop atTop) := by
  have hJ : freeLoss f sharpC = Tolerance.oracleC f := by
    rw [freeLoss, Tolerance.oracleC, unit_integral]
    exact congrArg _ (integral_congr_ae (theta_mul h))
  have e (ν : ℝ) : ν^(5:ℝ) = ν^5 := by rw [← Real.rpow_natCast]; norm_num
  constructor
  · intro hI
    have h1 := ends_limit E h hI
    rw [show (edgeInt f 5).toReal^(1+5:ℝ) = (edgeInt f 5).toReal^6 by
      rw [← Real.rpow_natCast]; norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ν hν
    rw [(hG ν hν).2, ENNReal.toReal_ofReal (hG ν hν).1, hJ, e]
  · refine fun hI => tendsto_atTop.2 fun M => ?_
    filter_upwards [ends_slow E h hI M, eventually_gt_atTop 0] with ν h1 hν
    rw [(hG ν hν).2, ENNReal.ofReal_le_ofReal_iff (hG ν hν).1, hJ, Real.rpow_neg hν.le, e] at h1
    have h2 : 0 < ν^5 := by positivity
    have h3 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.2 h1) h2.le
    rwa [mul_left_comm, mul_inv_cancel₀ h2.ne', mul_one] at h3

theorem PriceLaw.curve (hP : PriceLaw c) : EndLaw (conj priceP) sharpC (5^5/6^6 * c^6) 5 := by
  obtain ⟨-, K, -, -, hK⟩ := priceP_order
  exact conj_end (priceP_zero ▸ priceP_nonneg le_rfl) priceP_zero hP.pos hP hK fun s h => price_bin

/-- The end for bins, for the constant c of the price of a bin. -/
theorem bins_law_end (hP : PriceLaw c) (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    (edgeInt f 5 ≠ ⊤ → Tendsto (fun ν : ℝ => ν^5 * (budgetG f ν - Tolerance.oracleC f)) atTop
      (𝓝 (5^5/6^6 * c^6 * (edgeInt f 5).toReal^6))) ∧
    (edgeInt f 5 = ⊤ →
      Tendsto (fun ν : ℝ => ν^5 * (budgetG f ν - Tolerance.oracleC f)) atTop atTop) :=
  fifth_end (PriceLaw.curve hP) h fun _ hν =>
    ⟨(priceG_nonneg h le_rfl).trans (budgetG_ge_zero h hν), bins_leastLoss h hne hν⟩

end OracleCount.EdgePlaces
