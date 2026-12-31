import LossWeight.Near
import LossWeight.Generic

/-! # The weighted loss with at most l n^{1/3} bins

The limit is G(l) = sup over t ≥ 0 of G*(t) - l t. The lower bound holds at each price. For the
upper bound G* must have a derivative at the best price. So we first take a weight without flat
parts, and then compare v with such a weight between v and (1+δ) v. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk AlmostSure Budget

variable {v f : ℝ → ℝ} {a b l ε : ℝ}

/-- **Lower bound.** Partitions with at most l n^{1/3} bins are not better than G(l). -/
theorem fewW_ge (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => ∀ B, FreePartition B → (B.card:ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      (budgetGW v f l - ε) * (n:ℝ)^(1/3:ℝ) ≤ n * lossW v f X B := by
  obtain ⟨t₀, ht, hm⟩ := priceW_max hv h hl
  refine (pricedW_sure hv h ht hε).mono (Eventually.of_forall fun n X h1 B hB hc => ?_)
  have h2 := pricedW_le hv f ht X hB
  have h3 := mul_le_mul_of_nonneg_left hc ht
  rw [budgetGW_eq ht hm]
  linarith [(abs_le.mp h1).1]

/-- **Upper bound.** If v f has no flat parts, some partition has few bins and a loss close to G(l). -/
theorem fewW_generic (hv : Weight v a b) (h : H1Density f) (hg : Generic v (ext f)) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => ∃ B, FreePartition B ∧ (B.card:ℝ) ≤ (l+ε) * (n:ℝ)^(1/3:ℝ) ∧
      n * lossW v f X B ≤ (budgetGW v f l + ε) * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨t₀, ht, hm⟩ := priceW_max hv h hl
  rw [budgetGW_eq ht hm]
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
    refine (((pricedW_sure hv h hη0.le) hδ).and ((pricedW_sure hv h le_rfl) hδ)).mono ?_
    filter_upwards [cube_tendsto.eventually_ge_atTop (4/(ε*η))] with n hT X ⟨h1, h2⟩
    set T := (n:ℝ)^(1/3:ℝ)
    rw [div_le_iff₀ (by positivity)] at hT
    have hT0 : 0 ≤ T := by positivity
    obtain ⟨B, hB, h3⟩ := pricedW_near v f η X one_pos
    have h4 := pricedW_le hv f le_rfl X hB
    have h5 := mul_le_mul_of_nonneg_right (hm η hη0.le) hT0
    have h6 := abs_le.mp h1
    have h7 := abs_le.mp h2
    have h8 : 0 ≤ η * (B.card:ℝ) := by positivity
    refine ⟨B, hB, ?_, ?_⟩
    · refine le_of_mul_le_mul_left ?_ hη0
      linarith [h6.2, h7.1]
    · have h9 := mul_le_mul_of_nonneg_right hηε hT0
      have h10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 hε.le) hT0
      linarith [h6.2, mul_nonneg hη0.le hT0]
  · -- a positive maximizer
    set e := ε/(t₀+2) with he
    have he0 : 0 < e := by positivity
    have he1 : (t₀+2)*e = ε := by rw [he]; field_simp
    obtain ⟨η, hη0, hηt, hη1, hp, hq⟩ := slope_step (priceW_slope hv h hg ht0 hm) ht0
      (show 0 < e/4 by positivity)
    have hδ : 0 < e*η/8 := by positivity
    refine (((pricedW_sure hv h ht hδ).and
      ((pricedW_sure hv h (show 0 ≤ t₀+η by positivity)) hδ)).and
      ((pricedW_sure hv h (show 0 ≤ t₀-η by linarith)) hδ)).mono ?_
    filter_upwards [cube_tendsto.eventually_ge_atTop (2/(e*η))] with n hT X ⟨⟨h1, h2⟩, h3⟩
    set T := (n:ℝ)^(1/3:ℝ)
    rw [div_le_iff₀ (by positivity)] at hT
    have hT0 : 0 ≤ T := by positivity
    obtain ⟨B, hB, h4⟩ := pricedW_near v f t₀ X one_pos
    have k1 := pricedW_le hv f (show 0 ≤ t₀+η by positivity) X hB
    have k2 := pricedW_le hv f (show 0 ≤ t₀-η by linarith) X hB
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
    refine ⟨B, hB, c2.trans (by gcongr), ?_⟩
    have c3 := mul_le_mul_of_nonneg_left c1 ht
    have c4 : e*η*T ≤ e*T := by
      have := mul_le_mul_of_nonneg_left hη1 (mul_nonneg he0.le hT0)
      linarith
    rw [← he1]
    linarith [h1.2, mul_nonneg he0.le hT0]

/-- **Upper bound** for every weight. -/
theorem fewW_le (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => ∃ B, FreePartition B ∧ (B.card:ℝ) ≤ (l+ε) * (n:ℝ)^(1/3:ℝ) ∧
      n * lossW v f X B ≤ (budgetGW v f l + ε) * (n:ℝ)^(1/3:ℝ) := by
  set G := budgetGW v f l
  have hG : 0 ≤ G := budgetGW_nonneg hv h hl
  obtain ⟨c, hc, hcδ, hg⟩ := exists_generic hv h.dens.cont
    (show 0 < ε/(2*(G+1)) by positivity)
  have hw := tilt_weight hc.le hv
  have h1 : budgetGW (tilt v c) f l ≤ G + ε/2 := by
    have h2 : Weight (fun x => (1+c) * v x) ((1+c)*a) ((1+c)*b) :=
      ⟨hv.cont.const_mul _, mul_pos (by linarith) hv.pos,
        fun x => mul_le_mul_of_nonneg_left (hv.ge x) (by linarith),
        fun x => mul_le_mul_of_nonneg_left (hv.le x) (by linarith)⟩
    have h3 := (budgetGW_weight hw h2 h hl fun x => (tilt_bounds hc.le hv x).2).trans
      (budgetGW_smul hv h hl (by linarith))
    rw [lt_div_iff₀ (by positivity)] at hcδ
    have h4 : 0 ≤ c := hc.le
    change _ ≤ (1+c) * G at h3
    linarith
  refine (fewW_generic hw h hg hl (half_pos hε)).mono (Eventually.of_forall fun n X => ?_)
  rintro ⟨B, hB, h2, h3⟩
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  refine ⟨B, hB, h2.trans (mul_le_mul_of_nonneg_right (by linarith) hT), ?_⟩
  have h4 := lossW_mono hv hw h.dens.cont X hB fun x => (tilt_bounds hc.le hv x).1
  rw [lossW_ext, lossW_ext] at h4
  refine (mul_le_mul_of_nonneg_left h4 n.cast_nonneg).trans (h3.trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) hT

/-- The budget loss outside events of probability O(n^{-2}), before scaling. -/
theorem budgetW_sure (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => |n * budgetW v f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ - budgetGW v f l * (n:ℝ)^(1/3:ℝ)| ≤
      ε * (n:ℝ)^(1/3:ℝ) := by
  have hc : ContinuousAt (budgetGW v f) l := (budgetGW_cont hv h).continuousAt (Ioi_mem_nhds hl)
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  set r := min ρ l / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hρ hl)
  have hrρ : r < ρ := (half_lt_self (lt_min hρ hl)).trans_le (min_le_left _ _)
  have hrl : r < l := (half_lt_self (lt_min hρ hl)).trans_le (min_le_right _ _)
  have h2 : budgetGW v f (l-r) < budgetGW v f l + ε/2 := by
    have h3 := h1 (x := l-r) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr0]; exact hrρ)
    rw [Real.dist_eq] at h3
    linarith [(abs_lt.mp h3).2]
  have hs : 0 < min r (ε/2) := lt_min hr0 (half_pos hε)
  refine ((fewW_ge hv h hl hε).and (fewW_le hv h (sub_pos.mpr hrl) hs)).mono ?_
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
  · have h6 : (budgetGW v f l - ε)*T/n ≤ budgetW v f X ⌊l*T⌋₊ := by
      refine le_ciInf fun C => ?_
      rw [div_le_iff₀' hn']
      exact h3 C.1 C.2.1 ((Nat.cast_le.mpr C.2.2).trans (Nat.floor_le (by positivity)))
    rw [div_le_iff₀' hn'] at h6
    linarith
  · have h6 : (B.card:ℝ) ≤ l*T := h4.trans (mul_le_mul_of_nonneg_right
      (by linarith [min_le_left r (ε/2)]) hT0)
    have h7 := mul_le_mul_of_nonneg_left (budgetW_le hv f X hB (Nat.le_floor h6)) hn'.le
    have h8 := mul_le_mul_of_nonneg_right
      (by linarith [min_le_right r (ε/2)] : budgetGW v f (l-r) + min r (ε/2) ≤ budgetGW v f l + ε) hT0
    linarith

theorem budgetW_bdd (hv : Weight v a b) (h : H1Density f) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n →
    ∀ (X : Fin n → ℝ) (K : ℕ), budgetW v f X K ≤ D := by
  obtain ⟨D, hD0, hD⟩ := one_bin_bdd h
  have hb := hv.b_pos
  refine ⟨b*D, by positivity, fun n hn X K => ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have : IsEmpty {B : Bins // FreePartition B ∧ B.card ≤ 0} := by
      refine ⟨fun ⟨B, hB, h⟩ => ?_⟩
      obtain ⟨e, he, -⟩ := hB.covers 0 ⟨le_rfl, one_pos⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp h)] at he
      exact Finset.notMem_empty _ he
    rw [budgetW, Real.iInf_of_isEmpty]; positivity
  · refine (budgetW_le hv f X one_bin_free (by rw [Finset.card_singleton]; exact hK)).trans ?_
    have h2 := lossW_le hv h.dens.cont X one_bin_free
    rw [lossW_ext, histLoss_ext] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hD n hn X) hb.le)

/-- From a bound outside rare events to the limit in mean and outside rare events. -/
theorem limit_of_sure (h : H1Density f) {L : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {G D : ℝ} (hD0 : 0 ≤ D)
    (hm : ∀ n, 0 < n → Measurable fun X => n * L n X) (h0 : ∀ n X, 0 ≤ L n X)
    (hD : ∀ n, 0 < n → ∀ X, L n X ≤ D)
    (hs : ∀ ε : ℝ, 0 < ε → Sure f fun n X => |n * L n X - G * (n:ℝ)^(1/3:ℝ)| ≤ ε * (n:ℝ)^(1/3:ℝ)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂sampleLaw f n) atTop (𝓝 G) ∧
    ∀ ε : ℝ, 0 < ε → Sure f fun n X => |(n:ℝ)^(2/3:ℝ) * L n X - G| ≤ ε := by
  constructor
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h1 := mean_of_sure h (Z := fun n X => n * L n X) hD0 hm
      (fun n X => mul_nonneg (Nat.cast_nonneg n) (h0 n X))
      (fun n hn X => by
        rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hD n hn X) (Nat.cast_nonneg n))
      (c := fun n => G * (n:ℝ)^(1/3:ℝ)) (show 0 < ε/4 by positivity) (hs _ (by positivity))
    filter_upwards [h1, eventually_gt_atTop 0] with n h2 hn
    rw [integral_const_mul] at h2
    rw [Real.dist_eq]
    linarith [scale_two_thirds hn _ _ h2]
  · intro ε hε
    refine (hs ε hε).mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X h1 using scale_two_thirds hn _ _ h1

/-- The limit with at most l n^{1/3} bins. -/
theorem budgetW_tendsto (hv : Weight v a b) (h : H1Density f) (hl : 0 < l) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, budgetW v f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ ∂sampleLaw f n) atTop (𝓝 (budgetGW v f l)) ∧
    ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |(n:ℝ)^(2/3:ℝ) * budgetW v f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ - budgetGW v f l| ≤ ε := by
  obtain ⟨D, hD0, hD⟩ := budgetW_bdd hv h
  exact limit_of_sure h (L := fun n X => budgetW v f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) hD0
    (fun n hn => measurable_budgetW hv h hn _) (fun n X => budgetW_nonneg hv f X _)
    (fun n hn X => hD n hn X _) fun ε hε => budgetW_sure hv h hl hε

/-- The limit for the oracle. -/
theorem oracleW_tendsto (hv : Weight v a b) (h : H1Density f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleW v f X ∂sampleLaw f n) atTop
      (𝓝 (priceW v f 0)) ∧
    ∀ ε : ℝ, 0 < ε → Sure f fun n X => |(n:ℝ)^(2/3:ℝ) * oracleW v f X - priceW v f 0| ≤ ε := by
  obtain ⟨D, hD0, hD⟩ := budgetW_bdd hv h
  refine limit_of_sure h (L := fun n X => oracleW v f X) hD0
    (fun n hn => by simpa only [pricedW_zero] using measurable_pricedW hv h hn le_rfl)
    (fun n X => oracleW_nonneg hv f X) (fun n hn X => ?_)
    fun ε hε => by simpa only [pricedW_zero] using pricedW_sure hv h le_rfl hε
  have := budget_nonempty one_pos
  exact le_trans (le_ciInf fun B : {B : Bins // FreePartition B ∧ B.card ≤ 1} =>
    oracleW_le hv f X B.2.1) (hD n hn X 1)

end OracleCount.LossWeight
