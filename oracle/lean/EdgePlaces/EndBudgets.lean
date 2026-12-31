module

public import EdgePlaces.ConjEnd
public import EdgePlaces.Share
public import PseudoRegular.StageH
import Mathlib.Tactic

/-! # Many bins and many runs: `ends_limit` with p = 5

The limit loss with ν n^(1/3) bins is `budgetG f ν`, and with ν n^(1/3) runs `capG f ν`. Each is the
least value of ∫ θ f ψ(ν ρ/θ), with ψ = `conj P` for the price P of a bin or a run
(`bins_leastLoss`, `runs_leastLoss`). So both ends are `ends_limit`: `bins_end` and `runs_end`. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight Budget PseudoRegular
variable {f : ℝ → ℝ} {ν t : ℝ}

theorem bins_curve : EndLaw (conj priceP) sharpC (5^5/6^6 * cP^6) 5 := by
  obtain ⟨-, K, -, -, hK⟩ := priceP_order
  exact conj_end (priceP_zero ▸ priceP_nonneg le_rfl) priceP_zero cP_law.pos cP_law hK
    fun s h => price_bin

theorem runs_curve : EndLaw (conj priceU) sharpC (5^5/6^6 * cU^6) 5 := by
  obtain ⟨-, K, -, -, hK⟩ := priceU_order
  exact conj_end (priceP_zero ▸ priceP_nonneg le_rfl) priceU_zero cU_law.pos cU_law hK
    fun s h hs hh => (priceU_le_priceP hs).trans (price_bin hs hh)

theorem bins_leastLoss (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hν : 0 < ν) :
    leastLoss f (conj priceP) ν = ENNReal.ofReal (budgetG f ν) := by
  obtain ⟨t, ht, hB, hmass⟩ := share_price h hne hν
  rw [hB, ← priceG_theta h]
  exact leastLoss_conj h priceP_concave priceP_mono (priceP_nonneg le_rfl) hν ht
    (price_int h ht.le) hmass

theorem run_int (h : H1Density f) (ht : 0 ≤ t) :
    Integrable (fun x => theta f x * f x * priceU (t / f x)) unitVol := by
  have h1 : Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ) * priceU (t / f x)) unitVol :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (run_integrable h ht)
  exact h1.congr ((theta_mul h).mono fun x hx => by dsimp only; rw [hx])

theorem runG_theta (h : H1Density f) (t : ℝ) :
    ∫ x, theta f x * f x * priceU (t / f x) ∂unitVol = runG f t := by
  rw [runG, unit_integral]
  exact integral_congr_ae ((theta_mul h).mono fun x hx => by dsimp only; rw [hx])

theorem runs_leastLoss (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hν : 0 < ν) :
    leastLoss f (conj priceU) ν = ENNReal.ofReal (capG f ν) := by
  obtain ⟨t, ht, hm, hmass⟩ := positive_max h (by push Not at hne; exact hne) hν
  rw [capG_eq ht.le hm, ← runG_theta h]
  refine leastLoss_conj h priceU_concave (fun a ha b hb hab => priceU_mono ha hb hab)
    (priceU_nonneg le_rfl) hν ht (run_int h ht.le) ?_
  rw [← hmass, unit_integral]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : f x = 0
  · simp [startDens, theta, hx]
  · simp only [theta, slopeAt, startDens, sq_abs, hx, ite_false]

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

/-- **Many bins.** -/
theorem bins_end (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    (edgeInt f 5 ≠ ⊤ → Tendsto (fun ν : ℝ => ν^5 * (budgetG f ν - Tolerance.oracleC f)) atTop
      (𝓝 (5^5/6^6 * cP^6 * (edgeInt f 5).toReal^6))) ∧
    (edgeInt f 5 = ⊤ →
      Tendsto (fun ν : ℝ => ν^5 * (budgetG f ν - Tolerance.oracleC f)) atTop atTop) :=
  fifth_end bins_curve h fun _ hν =>
    ⟨(priceG_nonneg h le_rfl).trans (budgetG_ge_zero h hν), bins_leastLoss h hne hν⟩

/-- **Many runs.** -/
theorem runs_end (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    (edgeInt f 5 ≠ ⊤ → Tendsto (fun ν : ℝ => ν^5 * (capG f ν - Tolerance.oracleC f)) atTop
      (𝓝 (5^5/6^6 * cU^6 * (edgeInt f 5).toReal^6))) ∧
    (edgeInt f 5 = ⊤ →
      Tendsto (fun ν : ℝ => ν^5 * (capG f ν - Tolerance.oracleC f)) atTop atTop) :=
  fifth_end runs_curve h fun _ hν =>
    ⟨(runG_nonneg h le_rfl).trans (capG_ge_zero h hν), runs_leastLoss h hne hν⟩

end OracleCount.EdgePlaces
