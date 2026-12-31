module

public import Budget.LimitDeriv
public import Budget.LimitMeas
public import Budget.Duality
import Mathlib.Tactic

/-! # The limit with at most l n^{1/3} bins

Let t₀ be a maximizer of G*(t) - l t. A partition that is almost best at the price t₀ has about
l n^{1/3} bins, and its loss is about G(l) n^{1/3} (`three_prices`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure

variable {f : ℝ → ℝ} {l ε : ℝ}

theorem cube_tendsto : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- **Lower bound.** Partitions with at most l n^{1/3} bins are not better than G(l). -/
theorem few_bins_ge (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => ∀ B, FreePartition B → (B.card:ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      (budgetG f l - ε) * (n:ℝ)^(1/3:ℝ) ≤ n * histLoss f X B := by
  obtain ⟨t₀, ht, hm⟩ := priceG_max h hl
  refine ((priced_tendsto h ht).2 ε hε).mono (Eventually.of_forall fun n X h1 B hB hc => ?_)
  have h2 := pricedLoss_le f ht X hB
  have h3 := mul_le_mul_of_nonneg_left hc ht
  rw [budgetG_eq ht hm]
  linarith [(abs_le.mp h1).1]

/-- Every budget has a best price. -/
theorem bins_bestPrice (h : H1Density f) (hl : 0 < l) : ∃ t, BestPrice (priceG f) l t := by
  obtain ⟨t, ht, hm⟩ := priceG_max h hl
  exact ⟨t, ht, hm, fun h0 => priceG_slope h h0 hm⟩

/-- **Upper bound.** Some partition has few bins and a loss close to G(l). -/
theorem few_bins_le (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => ∃ B, FreePartition B ∧ (B.card:ℝ) ≤ (l+ε) * (n:ℝ)^(1/3:ℝ) ∧
      n * histLoss f X B ≤ (budgetG f l + ε) * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨t, ht⟩ := bins_bestPrice h hl
  obtain ⟨p, q, r, δ, hp, hq, hr, hδ, h1⟩ := three_prices ht hl hε
  rw [budgetG_eq ht.nonneg ht.max]
  refine ((((priced_tendsto h hp.le).2 _ (half_pos hδ)).and ((priced_tendsto h hq).2 _ hδ)).and
    ((priced_tendsto h hr).2 _ hδ)).mono ?_
  filter_upwards [cube_tendsto.eventually_ge_atTop (2/δ)] with n hT X ⟨⟨h2, h3⟩, h4⟩
  rw [div_le_iff₀ hδ] at hT
  obtain ⟨B, hB, h5⟩ := pricedLoss_near f p X one_pos
  exact ⟨B, hB, h1 _ _ _ (by positivity) (Nat.cast_nonneg _)
    (by linarith [pricedLoss_le f hq X hB, (abs_le.1 h3).1])
    (by linarith [pricedLoss_le f hr X hB, (abs_le.1 h4).1]) (by linarith [(abs_le.1 h2).2])⟩

/-- The budget loss outside events of probability O(n^{-2}), before scaling. -/
theorem budget_sure (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => |n * budgetLoss f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ - budgetG f l * (n:ℝ)^(1/3:ℝ)| ≤
      ε * (n:ℝ)^(1/3:ℝ) := by
  have hc : ContinuousAt (budgetG f) l := (budgetG_cont h).continuousAt (Ioi_mem_nhds hl)
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  set r := min ρ l / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hρ hl)
  have hrρ : r < ρ := (half_lt_self (lt_min hρ hl)).trans_le (min_le_left _ _)
  have hrl : r < l := (half_lt_self (lt_min hρ hl)).trans_le (min_le_right _ _)
  have h2 : budgetG f (l-r) < budgetG f l + ε/2 := by
    have h3 := h1 (x := l-r) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr0]; exact hrρ)
    rw [Real.dist_eq] at h3
    linarith [(abs_lt.mp h3).2]
  have hs : 0 < min r (ε/2) := lt_min hr0 (half_pos hε)
  refine ((few_bins_ge h hl hε).and (few_bins_le h (sub_pos.mpr hrl) hs)).mono ?_
  filter_upwards [cube_tendsto.eventually_ge_atTop (1/l), eventually_gt_atTop 0]
    with n hT hn X ⟨h3, B, hB, h4, h5⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 ≤ T := by positivity
  rw [div_le_iff₀ hl] at hT
  have hK : 0 < ⌊l*T⌋₊ := Nat.floor_pos.mpr (by linarith)
  have := budget_nonempty hK
  rw [abs_le]
  constructor
  · have h6 : (budgetG f l - ε)*T/n ≤ budgetLoss f X ⌊l*T⌋₊ := by
      refine le_ciInf fun C => ?_
      rw [div_le_iff₀' hn']
      exact h3 C.1 C.2.1 ((Nat.cast_le.mpr C.2.2).trans (Nat.floor_le (by positivity)))
    rw [div_le_iff₀' hn'] at h6
    linarith
  · have h6 : (B.card:ℝ) ≤ l*T := h4.trans (mul_le_mul_of_nonneg_right
      (by linarith [min_le_left r (ε/2)]) hT0)
    have h7 := mul_le_mul_of_nonneg_left (budgetLoss_le f X hB (Nat.le_floor h6)) hn'.le
    have h8 := mul_le_mul_of_nonneg_right
      (by linarith [min_le_right r (ε/2)] : budgetG f (l-r) + min r (ε/2) ≤ budgetG f l + ε) hT0
    linarith

/-- From n L to n^(2/3) L. -/
theorem scale_two_thirds {n : ℕ} (hn : 0 < n) (L G : ℝ)
    (h : |n * L - G * (n:ℝ)^(1/3:ℝ)| ≤ ε * (n:ℝ)^(1/3:ℝ)) : |(n:ℝ)^(2/3:ℝ) * L - G| ≤ ε := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have h1 : (n:ℝ) = (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) := by rw [← Real.rpow_add hn']; norm_num
  have h2 : n * L - G * (n:ℝ)^(1/3:ℝ) = ((n:ℝ)^(2/3:ℝ) * L - G) * (n:ℝ)^(1/3:ℝ) := by
    linear_combination L * h1
  rw [h2, abs_mul, abs_of_pos hT] at h
  exact le_of_mul_le_mul_right h hT

/-- **(2) The limit with at most l n^{1/3} bins**, in mean and outside events of probability
O(n^{-2}). -/
theorem budget_tendsto (h : H1Density f) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, budgetLoss f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ ∂GeneralPilot.sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
    ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |(n:ℝ)^(2/3:ℝ) * budgetLoss f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ - budgetG f l| ≤ ε := by
  constructor
  · obtain ⟨D, hD0, hD⟩ := budgetLoss_bdd h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h1 := mean_of_sure h (Z := fun n X => n * budgetLoss f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) hD0
      (fun n hn => (measurable_budgetLoss h hn _).const_mul _)
      (fun n X => mul_nonneg (Nat.cast_nonneg n) (budgetLoss_nonneg f X _))
      (fun n hn X => by
        rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hD n hn X _) (Nat.cast_nonneg n))
      (c := fun n => budgetG f l * (n:ℝ)^(1/3:ℝ)) (show 0 < ε/4 by positivity)
      (budget_sure h hl (by positivity))
    filter_upwards [h1, eventually_gt_atTop 0] with n h2 hn
    rw [integral_const_mul] at h2
    rw [Real.dist_eq]
    linarith [scale_two_thirds hn _ _ h2]
  · intro ε hε
    refine (budget_sure h hl hε).mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X h1 using scale_two_thirds hn _ _ h1

end OracleCount.Budget
