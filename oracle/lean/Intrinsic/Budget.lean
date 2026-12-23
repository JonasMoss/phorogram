module

public import Budget.LimitBudget
import Mathlib.Tactic

/-! Recover a hard cap from one-sided priced comparisons on a sample-dependent
family. The slope argument follows Budget.LimitBudget. Only the unrestricted
oracle is used for the lower comparisons. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic
open GeneralPilot Budget SharpCount AlmostSure

abbrev Menu := ∀ n : ℕ, (Fin n → ℝ) → Bins → Prop

/-- A grid with random mandatory cuts may depend on the whole sample.
The comparison only asks for witnesses at strictly positive prices. -/
def PriceAccess (f : ℝ → ℝ) (A : Menu) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ δ : ℝ, 0 < δ → WHP f fun n X =>
    ∃ B, FreePartition B ∧ A n X B ∧
      n * histLoss f X B + t * B.card ≤ pricedLoss f t X + δ * (n:ℝ)^(1/3:ℝ)

variable {f : ℝ → ℝ} {A : Menu} {l ε : ℝ}

private theorem likely {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : Sure f P) :
    WHP f P := fun _ hd => h.mostly hd

theorem PriceAccess.slack (ha : PriceAccess f A) (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    WHP f fun n X => ∃ B, FreePartition B ∧ A n X B ∧ (B.card:ℝ) ≤ (l+ε) * (n:ℝ)^(1/3:ℝ) ∧
      n * histLoss f X B ≤ (budgetG f l + ε) * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨t₀, ht, hm⟩ := priceG_max h hl
  rw [budgetG_eq ht hm]
  rcases ht.eq_or_lt with rfl | ht0
  · -- the maximizer 0
    set η := min 1 (ε/(2*(l+1))) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hηε : l*η + η ≤ ε/2 := by
      have h1 : η ≤ ε/(2*(l+1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hη1 : η ≤ 1 := min_le_left _ _
    have hδ : 0 < ε*η/4 := by positivity
    refine ((likely (((priced_tendsto h hη0.le).2 _ hδ).and ((priced_tendsto h le_rfl).2 _ hδ))).and (ha η hη0 _ hδ)).transfer ?_
    filter_upwards with n X ⟨⟨h1, h2⟩, B, hB, hA, h3⟩
    set T := (n:ℝ)^(1/3:ℝ)
    have hT0 : 0 ≤ T := by positivity
    have h4 := pricedLoss_le f le_rfl X hB
    have h5 := mul_le_mul_of_nonneg_right (hm η hη0.le) hT0
    have h6 := abs_le.mp h1
    have h7 := abs_le.mp h2
    have h8 : 0 ≤ η * (B.card:ℝ) := by positivity
    refine ⟨B, hB, hA, ?_, ?_⟩
    · refine le_of_mul_le_mul_left ?_ hη0
      linarith [h6.2, h7.1]
    · have h9 := mul_le_mul_of_nonneg_right hηε hT0
      have h10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 hε.le) hT0
      linarith [h6.2, mul_nonneg hη0.le hT0]
  · -- a positive maximizer
    set e := ε/(t₀+2) with he
    have he0 : 0 < e := by positivity
    have he1 : (t₀+2)*e = ε := by rw [he]; field_simp
    obtain ⟨η, hη0, hηt, hη1, hp, hq⟩ := slope_step (priceG_slope h ht0 hm) ht0
      (show 0 < e/4 by positivity)
    have hδ : 0 < e*η/8 := by positivity
    refine ((likely ((((priced_tendsto h ht).2 _ hδ).and
      ((priced_tendsto h (show 0 ≤ t₀+η by positivity)).2 _ hδ)).and
      ((priced_tendsto h (show 0 ≤ t₀-η by linarith)).2 _ hδ))).and (ha t₀ ht0 _ hδ)).transfer ?_
    filter_upwards with n X ⟨⟨⟨h1, h2⟩, h3⟩, B, hB, hA, h4⟩
    set T := (n:ℝ)^(1/3:ℝ)
    have hT0 : 0 ≤ T := by positivity
    have k1 := pricedLoss_le f (show 0 ≤ t₀+η by positivity) X hB
    have k2 := pricedLoss_le f (show 0 ≤ t₀-η by linarith) X hB
    have k3 := mul_le_mul_of_nonneg_right hp hT0
    have k4 := mul_le_mul_of_nonneg_right hq hT0
    rw [abs_le] at h1 h2 h3
    have c1 : (l-e)*T ≤ B.card := by
      refine le_of_mul_le_mul_left ?_ hη0
      linarith [h1.2, h2.1]
    have c2 : (B.card:ℝ) ≤ (l+e)*T := by
      refine le_of_mul_le_mul_left ?_ hη0
      linarith [h1.2, h3.1]
    have heε : e ≤ ε := by linarith [mul_nonneg ht he0.le]
    refine ⟨B, hB, hA, c2.trans (by gcongr), ?_⟩
    have c3 := mul_le_mul_of_nonneg_left c1 ht
    have c4 : e*η*T ≤ e*T := by
      have := mul_le_mul_of_nonneg_left hη1 (mul_nonneg he0.le hT0)
      linarith
    rw [← he1]
    linarith [h1.2, mul_nonneg he0.le hT0]

/-- Exact integer cap, with slack absorbed by continuity of the budget curve. -/
theorem PriceAccess.capped (ha : PriceAccess f A) (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    WHP f fun n X => ∃ B, FreePartition B ∧ A n X B ∧ B.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ ∧
      (n:ℝ)^(2/3:ℝ) * histLoss f X B ≤ budgetG f l + ε := by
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
  refine (ha.slack h (sub_pos.mpr hrl) hs).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨B,hB,hA,hc',hL⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  refine ⟨B,hB,hA,Nat.le_floor (hc'.trans (mul_le_mul_of_nonneg_right
    (by linarith [min_le_left r (ε/2)]) ht.le)), ?_⟩
  apply le_of_mul_le_mul_right _ ht
  rw [mul_right_comm, ← Real.rpow_add hn']
  norm_num
  exact hL.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right r (ε/2)]) ht.le)

/-- The capped truth comparator can be a fallback on exceptional samples.
The only upper comparison needed is against menu members under the cap. -/
theorem PriceAccess.mean (ha : PriceAccess f A) (h : H1Density f) (hl : 0 < l)
    (R : ∀ n : ℕ, (Fin n → ℝ) → ℝ) {M : ℝ} (hM : 0 < M)
    (hi : ∀ᶠ n : ℕ in atTop, Integrable (R n) (sampleLaw f n) ∧
      Integrable (fun X => ((n:ℝ)^(2/3:ℝ) * R n X)^2) (sampleLaw f n) ∧
      (∫ X, ((n:ℝ)^(2/3:ℝ) * R n X)^2 ∂sampleLaw f n) ≤ M)
    (hc : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      budgetLoss f X ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ R n X ∧
      ∀ B, FreePartition B → A n X B → B.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ →
        R n X ≤ histLoss f X B) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw f n)
      atTop (𝓝 (budgetG f l)) := by
  have hp := sampleLaw_prob h
  have ho := (budget_tendsto h hl).1
  have hg : 0 ≤ budgetG f l := ge_of_tendsto ho (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (integral_nonneg fun X => budgetLoss_nonneg _ _ _))
  refine tendsto_order.mpr ⟨fun a ha' => ?_, fun b hb => ?_⟩
  · obtain ⟨D, -, hD⟩ := budgetLoss_bdd h
    filter_upwards [ho.eventually (lt_mem_nhds ha'),hi,hc,eventually_gt_atTop 0]
      with n hn i c hn'
    have io (K : ℕ) : Integrable (fun X => budgetLoss f X K) (sampleLaw f n) := by
      refine (integrable_const D).mono' (measurable_budgetLoss h hn' K).aestronglyMeasurable
        (ae_of_all _ fun X => ?_)
      rw [Real.norm_of_nonneg (budgetLoss_nonneg _ _ _)]
      exact hD n hn' X K
    exact hn.trans_le (mul_le_mul_of_nonneg_left
      (integral_mono_ae (io _) i.1 (c.mono fun _ hx => hx.1)) (by positivity))
  let ε := (b - budgetG f l)/4
  have he : 0 < ε := by unfold ε; linarith
  let t := ε/M
  have ht : 0 < t := by unfold t; positivity
  have htm : t*M = ε := div_mul_cancel₀ _ hM.ne'
  filter_upwards [ha.capped h hl he (t*ε) (by positivity),hi,hc] with n hn i c
  obtain ⟨E,hE,hpE,hgood⟩ := hn
  let Y (X : Fin n → ℝ) := (n:ℝ)^(2/3:ℝ) * R n X
  let μ := sampleLaw f n
  have i1 : Integrable (fun _ : Fin n → ℝ => budgetG f l + ε) μ := integrable_const _
  have i2 : Integrable (fun X => t * (Y X)^2) μ := i.2.1.const_mul _
  have i3 : Integrable (Eᶜ.indicator (fun _ => 1/t)) μ :=
    (integrable_const _).indicator hE.compl
  have hu : (∫ X, Y X ∂μ) ≤ ∫ X, budgetG f l + ε + t * (Y X)^2 +
      Eᶜ.indicator (fun _ => 1/t) X ∂μ := by
    refine integral_mono_ae (i.1.const_mul _) ((i1.add i2).add i3) ?_
    filter_upwards [c] with X hx
    change Y X ≤ budgetG f l + ε + t * (Y X)^2 + Eᶜ.indicator (fun _ => 1/t) X
    by_cases hxE : X ∈ E
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hxE)]
      obtain ⟨B,hB,hA,hK,hL⟩ := hgood X hxE
      exact ((mul_le_mul_of_nonneg_left (hx.2 B hB hA hK) (by positivity :
        0 ≤ (n:ℝ)^(2/3:ℝ))).trans hL).trans (by linarith [mul_nonneg ht.le (sq_nonneg (Y X))])
    · rw [indicator_of_mem (mem_compl hxE)]
      have haux : Y X ≤ t * (Y X)^2 + 1/t := by
        field_simp
        nlinarith only [sq_nonneg (t * Y X - 1), sq_nonneg (t * Y X)]
      linarith
  have i12 : Integrable (fun X => budgetG f l + ε + t * (Y X)^2) μ := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const,
    integral_const_mul, integral_indicator hE.compl, setIntegral_const] at hu
  simp only [μ, probReal_univ, smul_eq_mul] at hu
  have hprob : (sampleLaw f n).real Eᶜ * (1/t) ≤ ε := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ ht, mul_comm ε]
    exact hpE
  unfold Y at hu
  rw [integral_const_mul] at hu
  have hbound := (mul_le_mul_of_nonneg_left i.2.2 ht.le).trans_eq htm
  change (n:ℝ)^(2/3:ℝ) * (∫ X, R n X ∂sampleLaw f n) < b
  linarith only [hu, hprob, hbound, show budgetG f l + 3*ε < b by unfold ε; linarith]

end OracleCount.Intrinsic
