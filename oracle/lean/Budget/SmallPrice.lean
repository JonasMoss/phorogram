module

public import Budget.SmallChoice
public import Budget.PriceLimit
import Mathlib.Tactic

/-! # The linear density and the function P

For the linear density G*(t) lies between I P(2t/3) and I P(2t), where I is the integral of the
density to the power 2/3 (`priceG_bounds`). So P is close to G*, and G* is the limit of the mean
least value (`least_tendsto`). For small prices the near minimizers have small excess
(`near_small`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure SharpCount

variable {t : ℝ} {n : ℕ}

/-- The integral of the linear density to the power 2/3. -/
def linI : ℝ := ∫ x in (0:ℝ)..1, (density x)^(2/3:ℝ)

theorem density_cont : Continuous density := by unfold density; fun_prop

theorem linI_int : IntervalIntegrable (fun x => (density x)^(2/3:ℝ)) volume 0 1 :=
  (density_cont.rpow_const fun _ => .inr (by norm_num)).intervalIntegrable _ _

theorem linI_pos : 0 < linI :=
  intervalIntegral.intervalIntegral_pos_of_pos_on linI_int (fun x hx =>
    Real.rpow_pos_of_pos (by linarith [(density_bounds (Ioo_subset_Icc_self hx)).1]) _) zero_lt_one

theorem density_deriv (x : ℝ) : deriv density x = 1 := by
  have h : HasDerivAt density 1 x := (hasDerivAt_id' x).const_add _
  exact h.deriv

theorem priceG_density (t : ℝ) :
    priceG density t = ∫ x in (0:ℝ)..1, (density x)^(2/3:ℝ) * priceP (t/density x) := by
  simp only [priceG, density_deriv, abs_one, mul_one]

theorem priceG_bounds (ht : 0 ≤ t) : linI*priceP (2/3*t) ≤ priceG density t ∧
    priceG density t ≤ linI*priceP (2*t) := by
  have hi : IntervalIntegrable (fun x => (density x)^(2/3:ℝ) * priceP (t/density x))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ((density_cont.rpow_const fun _ => .inr (by norm_num)).continuousOn).mul
      (priceP_cont.comp (continuousOn_const.div density_cont.continuousOn fun x hx => ?_)
        fun x hx => ?_)
    · linarith [(density_bounds hx).1]
    · exact div_nonneg ht (by linarith [(density_bounds hx).1])
  rw [priceG_density, linI, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  constructor <;> refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx => ?_
  · exact linI_int.mul_const _
  · exact hi
  · obtain ⟨h1, h2⟩ := density_bounds hx
    refine mul_le_mul_of_nonneg_left (priceP_mono (mem_Ici.mpr (by positivity))
      (mem_Ici.mpr (div_nonneg ht (by linarith))) ?_) (Real.rpow_nonneg (by linarith) _)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · exact hi
  · exact linI_int.mul_const _
  · obtain ⟨h1, h2⟩ := density_bounds hx
    refine mul_le_mul_of_nonneg_left (priceP_mono (mem_Ici.mpr (div_nonneg ht (by linarith)))
      (mem_Ici.mpr (by positivity)) ?_) (Real.rpow_nonneg (by linarith) _)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem priceG_zero : priceG density 0 = linI*sharpC := by
  obtain ⟨h1, h2⟩ := priceG_bounds le_rfl
  rw [mul_zero, priceP_zero] at h1 h2
  exact le_antisymm h2 h1

theorem lin_law : densLaw lin = densLaw density := density_h1.law_ext

/-- The limit of the mean least value. -/
theorem least_tendsto (ht : 0 ≤ t) : Tendsto (fun n : ℕ =>
    (∫ X, least t n X ∂iidLaw (densLaw lin) n) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 (priceG density t)) := by
  refine (priced_tendsto density_h1 ht).1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [least_priced hn, sampleLaw, lin_law]

/-- For small prices all near minimizers have small excess. -/
theorem near_small {c : ℝ} (hc : 0 < c) : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ ∀ t, 0 < t → t ≤ t₁ →
    Mostly density (1/4) fun n X => ∀ B, FreePartition B →
      val (2*t) n (draw n X) B ≤ least (2*t) n X + t/2 → Excess density X B c := by
  obtain ⟨η, hη, hP⟩ := priceP_near_zero (show 0 < c/(4*linI) by have := linI_pos; positivity)
  refine ⟨min 1 (η/4), by positivity, min_le_left _ _, fun t ht htt => ?_⟩
  have h1 : priceG density (2*t) ≤ priceG density 0 + c/4 := by
    refine (priceG_bounds (by positivity)).2.trans ?_
    have h2 := hP (2*(2*t)) (by positivity) (by linarith [htt.trans (min_le_right _ _)])
    rw [priceP_zero] at h2
    rw [priceG_zero]
    calc linI*priceP (2*(2*t)) ≤ linI*(sharpC + c/(4*linI)) :=
          mul_le_mul_of_nonneg_left h2 linI_pos.le
      _ = _ := by have := linI_pos.ne'; field_simp
  have s1 := (priced_tendsto density_h1 (show 0 ≤ 2*t by positivity)).2 (c/8) (by positivity)
  have s2 := (priced_tendsto density_h1 le_rfl).2 (c/8) (by positivity)
  refine ((s1.and s2).mostly (show (0:ℝ) < 1/4 by norm_num)).transfer le_rfl ?_
  filter_upwards [eventually_gt_atTop 0, large_root (1/c)] with n hn hT X ⟨h3, h4⟩ B hB hv
  refine ⟨hB, ?_⟩
  set T := (n:ℝ)^(1/3:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  rw [div_le_iff₀ hc] at hT
  have h5 : pricedLoss density 0 X ≤ n*oracleLoss density X := by
    rw [← div_le_iff₀' hn']
    have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, PartOn.free.mp (.single one_pos)⟩⟩
    refine le_ciInf fun C => ?_
    rw [div_le_iff₀' hn']
    simpa using pricedLoss_le density le_rfl X C.2
  rw [val_loss _ hn X (PartOn.free.mpr hB), ← least_priced hn] at hv
  have h6 := (abs_le.mp h3).2
  have h7 := (abs_le.mp h4).1
  have h8 : (0:ℝ) ≤ 2*t*B.card := by positivity
  have h9 := mul_le_mul_of_nonneg_right h1 hT0.le
  have h10 : t ≤ 1 := htt.trans (min_le_left _ _)
  nlinarith

/-- The mean least value for the price 2 is of the order of the cube root of n. -/
theorem least_mean : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ᶠ n : ℕ in atTop,
    (∫ X, (least 2 n X + 1) ∂iidLaw (densLaw lin) n) ≤ A₀*(n:ℝ)^(1/3:ℝ) := by
  have := lin_dens.prob
  have hG : 0 ≤ priceG density 2 :=
    (mul_nonneg linI_pos.le (priceP_nonneg (by norm_num))).trans (priceG_bounds (by norm_num)).1
  refine ⟨priceG density 2 + 2, by positivity, ?_⟩
  filter_upwards [(least_tendsto (t := 2) (by norm_num)).eventually_le_const (lt_add_one _),
    eventually_gt_atTop 0, large_root 1] with n h1 hn hT
  rw [div_le_iff₀ (by linarith)] at h1
  rw [integral_add (least_integrable hn (by norm_num)) (integrable_const _), integral_const,
    probReal_univ, one_smul]
  linarith

end OracleCount.Budget
