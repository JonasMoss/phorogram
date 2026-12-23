module

public import Tolerance.Budget
import Mathlib.Tactic

/-! # How many bins are needed for a loss close to the least loss

`leastBins f X τ` is the least number of bins of a partition with loss at most the least loss plus
τ. For τ = δ n^{-2/3} it is about l n^{1/3}, where l solves G(l) = O + δ (`needed_sure`,
`needed_whp`). For small δ this l has the order Q^{6/5} δ^{-1/5} with constants that do not depend
on the density (`needL_order`). If Q is infinite, more bins are needed (`needL_slow`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk AlmostSure SharpCount Budget

variable {f : ℝ → ℝ} {n : ℕ} {τ δ ε : ℝ}

/-- The least number of bins with a loss at most τ above the least loss. -/
def leastBins (f : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) : ℕ :=
  sInf {k | ∃ B : Bins, FreePartition B ∧ B.card = k ∧ histLoss f X B ≤ oracleLoss f X + τ}

theorem leastBins_le (f : ℝ → ℝ) (X : Fin n → ℝ) {B : Bins} (hB : FreePartition B)
    (h : histLoss f X B ≤ oracleLoss f X + τ) : leastBins f X τ ≤ B.card :=
  Nat.sInf_le ⟨B, hB, rfl, h⟩

/-- For a positive tolerance the least number is attained. -/
theorem leastBins_spec (f : ℝ → ℝ) (X : Fin n → ℝ) (hτ : 0 < τ) : ∃ B : Bins, FreePartition B ∧
    B.card = leastBins f X τ ∧ histLoss f X B ≤ oracleLoss f X + τ := by
  have h0 : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, one_bin_free⟩⟩
  obtain ⟨B, h⟩ := exists_lt_of_ciInf_lt (show oracleLoss f X < oracleLoss f X + τ by linarith)
  exact Nat.sInf_mem (s := {k | ∃ B : Bins, FreePartition B ∧ B.card = k ∧
    histLoss f X B ≤ oracleLoss f X + τ}) ⟨_, B.1, B.2, rfl, h.le⟩

/-- The priced loss at the price zero is the least loss. -/
theorem priced_zero (f : ℝ → ℝ) (hn : 0 < n) (X : Fin n → ℝ) :
    pricedLoss f 0 X = n * oracleLoss f X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, one_bin_free⟩⟩
  refine le_antisymm ?_ (le_ciInf fun C => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_ciInf fun C => ?_
    rw [div_le_iff₀' hn']
    simpa using pricedLoss_le f le_rfl X C.2
  · rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (oracleLoss_le f X C.2) hn'.le

theorem oracle_sure (h : H1Density f) (hε : 0 < ε) : Sure f fun n X =>
    |n * oracleLoss f X - oracleC f * (n:ℝ)^(1/3:ℝ)| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  refine ((priced_tendsto h le_rfl).2 ε hε).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X h1
  rwa [priced_zero f hn, priceG_oracle] at h1

/-- **The number of bins for a loss within δ n^{-2/3} of the least loss** is l n^{1/3}, where
G(l) = O + δ. It suffices that the tolerance times n^{2/3} tends to δ. -/
theorem needed_sure_seq (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hδ : 0 < δ)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 δ)) (hε : 0 < ε) :
    Sure f fun n X => |(leastBins f X (τ n) : ℝ) - needL f δ * (n:ℝ)^(1/3:ℝ)| ≤
      ε * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨hl, hG, -⟩ := needL_spec h hne hδ
  obtain ⟨l, hle⟩ : ∃ l, l = needL f δ := ⟨_, rfl⟩
  rw [← hle] at hl hG ⊢
  obtain ⟨r, hr0, hrl, hrε⟩ : ∃ r, 0 < r ∧ r < l ∧ r ≤ ε :=
    ⟨min (l/2) ε, lt_min (half_pos hl) hε, (min_le_left _ _).trans_lt (half_lt_self hl),
      min_le_right _ _⟩
  have hs := budget_strict h hne
  have a1 := hs (mem_Ioi.2 (sub_pos.2 hrl)) hl (sub_lt_self l hr0)
  have a2 := hs hl (mem_Ioi.2 (show 0 < l + r/2 by positivity)) (by linarith)
  rw [hG] at a1 a2
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e, 0 < e ∧ oracleC f + δ + 4*e ≤ budgetG f (l-r) ∧
      budgetG f (l+r/2) + 4*e ≤ oracleC f + δ ∧ e ≤ r/2 := by
    refine ⟨min (min ((budgetG f (l-r) - (oracleC f + δ))/4)
      ((oracleC f + δ - budgetG f (l+r/2))/4)) (r/2), lt_min (lt_min (by linarith) (by linarith))
      (half_pos hr0), ?_, ?_, min_le_right _ _⟩
    · linarith [(min_le_left _ (r/2)).trans (min_le_left ((budgetG f (l-r) - (oracleC f + δ))/4)
        ((oracleC f + δ - budgetG f (l+r/2))/4))]
    · linarith [(min_le_left _ (r/2)).trans (min_le_right ((budgetG f (l-r) - (oracleC f + δ))/4)
        ((oracleC f + δ - budgetG f (l+r/2))/4))]
  refine ((oracle_sure h he0).and ((few_bins_ge h (sub_pos.2 hrl) he0).and
    (few_bins_le h (show 0 < l + r/2 by positivity) he0))).mono ?_
  filter_upwards [eventually_gt_atTop 0, hτ.eventually_lt_const (show δ < δ + e by linarith),
    hτ.eventually_const_lt (show δ - e < δ by linarith), hτ.eventually_const_lt hδ]
    with n hn t1 t2 t3 X ⟨h1, h2, h3⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have hτ0 : 0 < τ n := pos_of_mul_pos_right t3 (by positivity)
  have hnτ : n * τ n = ((n:ℝ)^(2/3:ℝ) * τ n) * (n:ℝ)^(1/3:ℝ) := by
    rw [mul_right_comm, ← Real.rpow_add hn']; norm_num
  have t4 := mul_lt_mul_of_pos_right t1 hT
  have t5 := mul_lt_mul_of_pos_right t2 hT
  rw [← hnτ] at t4 t5
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  have b1 := mul_le_mul_of_nonneg_right he1 hT.le
  have b2 := mul_le_mul_of_nonneg_right he2 hT.le
  have b3 := mul_le_mul_of_nonneg_right he3 hT.le
  have b4 := mul_le_mul_of_nonneg_right hrε hT.le
  have b5 := mul_pos he0 hT
  refine abs_le.2 ⟨?_, ?_⟩
  · obtain ⟨B, hB, hc, hL⟩ := leastBins_spec f X hτ0
    by_contra h6
    have h7 := h2 B hB (by rw [hc]; linarith)
    have h8 := mul_le_mul_of_nonneg_left hL hn'.le
    linarith
  · obtain ⟨B, hB, hc, hL⟩ := h3
    have h6 : (leastBins f X (τ n) : ℝ) ≤ B.card := by
      refine Nat.cast_le.2 (leastBins_le f X hB (le_of_mul_le_mul_left ?_ hn'))
      linarith
    linarith

theorem needed_sure (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hδ : 0 < δ)
    (hε : 0 < ε) : Sure f fun n X => |(leastBins f X (δ * (n:ℝ)^(-(2/3):ℝ)) : ℝ) -
      needL f δ * (n:ℝ)^(1/3:ℝ)| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  refine needed_sure_seq h hne hδ (tendsto_const_nhds.congr' ?_) hε
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_left_comm, ← Real.rpow_add hn']; simp

/-- The same in probability, for the ratio to n^{1/3}. -/
theorem needed_whp (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hδ : 0 < δ)
    (hε : 0 < ε) : WHP f fun n X => |(leastBins f X (δ * (n:ℝ)^(-(2/3):ℝ)) : ℝ) /
      (n:ℝ)^(1/3:ℝ) - needL f δ| ≤ ε := by
  refine WHP.of_mostly fun η hη => ((needed_sure h hne hδ hε).mostly hη).transfer le_rfl ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X h1
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h2 : (leastBins f X (δ * (n:ℝ)^(-(2/3):ℝ)) : ℝ) / (n:ℝ)^(1/3:ℝ) - needL f δ =
      ((leastBins f X (δ * (n:ℝ)^(-(2/3):ℝ)) : ℝ) - needL f δ * (n:ℝ)^(1/3:ℝ)) /
        (n:ℝ)^(1/3:ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hT.ne']
  rwa [h2, abs_div, abs_of_pos hT, div_le_iff₀ hT]

/-- The needed budget grows without bound as the tolerance falls. -/
theorem needL_top (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (needL f) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hb : 0 < max b 1 := one_pos.trans_le (le_max_right _ _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (sub_pos.2 (budget_gt h hne hb)))] with δ hδ h1
  obtain ⟨h2, h3, -⟩ := needL_spec h hne hδ
  by_contra h4
  have h5 := budgetG_anti h h2 hb ((not_le.1 h4).le.trans (le_max_left _ _))
  linarith [mem_Iio.1 h1]

theorem fifth_root {c Q : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q) (hδ : 0 < δ) :
    (c * Q^6 / δ)^(1/5:ℝ) = c^(1/5:ℝ) * Q^(6/5:ℝ) * δ^(-(1/5):ℝ) := by
  rw [Real.div_rpow (by positivity) hδ.le, Real.mul_rpow hc (by positivity),
    ← Real.rpow_natCast Q 6, ← Real.rpow_mul hQ, Real.rpow_neg hδ.le, div_eq_mul_inv]
  norm_num

theorem fifth_pow {l : ℝ} (hl : 0 ≤ l) : (l^5)^(1/5:ℝ) = l := by
  rw [← Real.rpow_natCast l 5, ← Real.rpow_mul hl]; norm_num

/-- **The number of bins grows like δ^{-1/5}** as the tolerance δ n^{-2/3} becomes small on the
scale n^{-2/3}. The constants do not depend on the density. Q = ∫ |f'|^{2/3} f^{-1/6} is finite. -/
theorem needL_order : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
      (∀ᶠ δ : ℝ in 𝓝[>] 0, c * (budgetQ f).toReal^(6/5:ℝ) * δ^(-(1/5):ℝ) ≤ needL f δ) ∧
      ∀ δ : ℝ, 0 < δ → needL f δ ≤ K * (budgetQ f).toReal^(6/5:ℝ) * δ^(-(1/5):ℝ) := by
  obtain ⟨c, K, hc, h1⟩ := budget_order
  refine ⟨c^(1/5:ℝ), (max K 1)^(1/5:ℝ), by positivity, by positivity, fun f h hne hQ => ?_⟩
  obtain ⟨h2, h3⟩ := h1 f h hne hQ
  have hq : 0 ≤ (budgetQ f).toReal := ENNReal.toReal_nonneg
  refine ⟨?_, fun δ hδ => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, (needL_top h hne).eventually h2] with δ hδ h4
    have hδ' : 0 < δ := hδ
    obtain ⟨hl, h5, -⟩ := needL_spec h hne hδ'
    have h6 : c * (budgetQ f).toReal^6 / needL f δ ^ 5 ≤ δ := by
      rw [h5] at h4; exact h4.trans_eq (add_sub_cancel_left _ _)
    rw [← fifth_root hc.le hq hδ', ← fifth_pow hl.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_le_iff₀ (by positivity)] at h6
    rw [div_le_iff₀ hδ']; linarith
  · obtain ⟨hl, h5, -⟩ := needL_spec h hne hδ
    have h4 := h3 _ hl
    have h6 : δ ≤ K * (budgetQ f).toReal^6 / needL f δ ^ 5 := by
      rw [h5] at h4; exact (add_sub_cancel_left _ _).symm.trans_le h4
    have hK : (0:ℝ) ≤ max K 1 := zero_le_one.trans (le_max_right _ _)
    rw [← fifth_root hK hq hδ, ← fifth_pow hl.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)] at h6
    rw [le_div_iff₀ hδ]
    have h7 := mul_le_mul_of_nonneg_right (le_max_left K 1) (pow_nonneg hq 6)
    linarith

/-- If Q is infinite, then the number of bins grows faster than δ^{-1/5}. -/
theorem needL_slow (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hQ : budgetQ f = ⊤) :
    Tendsto (fun δ : ℝ => δ^(1/5:ℝ) * needL f δ) (𝓝[>] 0) atTop := by
  have h1 := (tendsto_rpow_atTop (show (0:ℝ) < 1/5 by norm_num)).comp
    ((budget_slow h hQ).comp (needL_top h hne))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  obtain ⟨hl, h2, -⟩ := needL_spec h hne hδ'
  have h3 : budgetG f (needL f δ) - sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) = δ := by
    rw [h2]; exact add_sub_cancel_left _ _
  simp only [Function.comp_apply, h3]
  rw [Real.mul_rpow (by positivity) hδ'.le, fifth_pow hl.le, mul_comm]

end OracleCount.Tolerance
