module

public import Budget.PriceUpper
public import AlmostSure.OracleLoss
import Mathlib.Tactic

/-! # From sure events to means

If Z is of size at most D n and close to c outside small events, then its mean is close to c.
This is `AlmostSure.mean_near` for a general statistic. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure

variable {f : ℝ → ℝ} {t : ℝ}

/-- The loss of one bin is bounded. -/
theorem one_bin_bdd (h : H1Density f) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ,
    histLoss f X {((0:ℝ),(1:ℝ))} ≤ D := by
  have hc := h.dens.cont
  have hi : IntervalIntegrable (fun x => ext f x ^ 2) volume 0 1 :=
    (hc.pow 2).intervalIntegrable _ _
  have h0 : 0 ≤ ∫ x in (0:ℝ)..1, ext f x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨2 * (∫ x in (0:ℝ)..1, ext f x ^ 2) + 2, by positivity, fun n hn X => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hB : FreePartition {((0:ℝ),(1:ℝ))} := PartOn.free.mp (.single one_pos)
  rw [← histLoss_ext]
  refine le_of_mul_le_mul_left ?_ hn'
  rw [← AlmostSure.cost_eq hc hn X hB, Finset.sum_singleton, binCost]
  refine mul_le_mul_of_nonneg_left ?_ hn'.le
  set r := (cnt (draw n X) 0 1 : ℝ) / (n * (1 - 0)) with hr
  have h1 : 0 ≤ r := by rw [hr, sub_zero]; positivity
  have h2 : r ≤ 1 := by
    rw [hr, sub_zero, mul_one, div_le_one hn']; exact_mod_cast cnt_le (draw n X) 0 1
  calc (∫ x in (0:ℝ)..1, (ext f x - r)^2) ≤ ∫ x in (0:ℝ)..1, (2 * ext f x ^ 2 + 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (((hc.sub continuous_const).pow 2).intervalIntegrable _ _)
          ((hi.const_mul 2).add intervalIntegrable_const) fun x _ => ?_
        nlinarith [sq_nonneg (ext f x + r)]
    _ = _ := by
        rw [intervalIntegral.integral_add (hi.const_mul 2) intervalIntegrable_const,
          intervalIntegral.integral_const_mul]
        simp

theorem pricedLoss_bdd (h : H1Density f) (ht : 0 ≤ t) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n →
    ∀ X : Fin n → ℝ, pricedLoss f t X ≤ D * n := by
  obtain ⟨D, hD0, hD⟩ := one_bin_bdd h
  refine ⟨D + t, by positivity, fun n hn X => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := pricedLoss_le f ht X (PartOn.free.mp (.single one_pos))
  have h2 := mul_le_mul_of_nonneg_left (hD n hn X) (zero_le_one.trans hn1)
  have h3 := mul_le_mul_of_nonneg_left hn1 ht
  rw [Finset.card_singleton, Nat.cast_one, mul_one] at h1
  linarith

/-- The mean is close to c when the statistic is. -/
theorem mean_of_sure (h : H1Density f) {Z : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hm : ∀ n, 0 < n → Measurable (Z n)) (h0 : ∀ n X, 0 ≤ Z n X)
    (hD : ∀ n, 0 < n → ∀ X, Z n X ≤ D * n) {c : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hc : Sure f fun n X => |Z n X - c n| ≤ ε * (n:ℝ)^(1/3:ℝ)) :
    ∀ᶠ n : ℕ in atTop, |(∫ X, Z n X ∂sampleLaw f n) - c n| ≤ 2 * ε * (n:ℝ)^(1/3:ℝ) := by
  have : IsProbabilityMeasure (densLaw f) := h.prob
  obtain ⟨C, hC⟩ := hc
  have t1 : Tendsto (fun n : ℕ => (2*D+ε) * |C| / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => C / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hC, t1.eventually_le_const hε, t2.eventually_lt_const one_pos,
    eventually_gt_atTop 0] with n ⟨E, h1, h2, h3⟩ h4 h5 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hn1 (by norm_num)
  have hTn : T ≤ n := by
    calc T ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have hZ (X : Fin n → ℝ) : 0 ≤ Z n X ∧ Z n X ≤ D * n := ⟨h0 n X, hD n hn X⟩
  have hne : E.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty.mp hE, compl_empty, probReal_univ] at h2
    linarith
  obtain ⟨X₀, hX₀⟩ := hne
  have hcn : |c n| ≤ D * n + ε * T := by
    have := abs_le.mp (h3 X₀ hX₀)
    have h6 := hZ X₀
    rw [abs_le]; constructor <;> linarith [this.1, this.2, h6.1, h6.2]
  have hb (X : Fin n → ℝ) : |Z n X - c n| ≤
      ε * T + Eᶜ.indicator (fun _ => 2 * (D * n) + ε * T) X := by
    by_cases hX : X ∈ E
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hX), add_zero]; exact h3 X hX
    · rw [indicator_of_mem hX]
      have h6 := hZ X
      have h7 := abs_le.mp hcn
      have h8 : 0 ≤ ε * T := by positivity
      rw [abs_le]; constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have hi : Integrable (Z n) (sampleLaw f n) :=
    Integrable.of_bound (hm n hn).aestronglyMeasurable (D * n)
      (Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (h0 n X)]; exact hD n hn X)
  have hi2 : Integrable (Eᶜ.indicator fun _ : Fin n → ℝ => 2 * (D * n) + ε * T) (sampleLaw f n) :=
    (integrable_const _).indicator h1.compl
  have h9 : (∫ X, Z n X ∂sampleLaw f n) - c n = ∫ X, (Z n X - c n) ∂sampleLaw f n := by
    rw [integral_sub hi (integrable_const _)]; simp
  rw [h9]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hi.sub
    (integrable_const _)).abs ((integrable_const _).add hi2) hb).trans ?_)
  rw [integral_add' (integrable_const _) hi2, integral_indicator h1.compl, setIntegral_const,
    smul_eq_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h10 : (sampleLaw f n).real Eᶜ * (2 * (D * n) + ε * T) ≤ ε := by
    refine le_trans ?_ h4
    calc _ ≤ |C| / (n:ℝ)^2 * ((2*D+ε) * n) := by
          refine mul_le_mul (h2.trans (by gcongr; exact le_abs_self C)) ?_ (by positivity)
            (by positivity)
          nlinarith
      _ = _ := by field_simp
  nlinarith

end OracleCount.Budget
