module

public import Budget.Main
public import Threshold.Enough
import Mathlib.Tactic

/-! # The loss with few bins as a function of the budget

G(l) is the limit of n^{2/3} times the least loss with at most l n^{1/3} bins, and O is the constant
of the oracle. For a density that is not uniform, G is continuous and strictly decreasing on (0,∞)
with values in (O,∞), it tends to ∞ at 0 and to O at ∞. So G(l) = O + δ has exactly one solution for
each δ > 0 (`budget_level`). All maximizers of G*(t) - l t are positive (`max_pos`), which gives the
places of the bins for every l (`bins_place_all`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk AlmostSure Budget

variable {f : ℝ → ℝ} {l t δ : ℝ}

/-- The constant O of the oracle: n^{2/3} times the least loss tends to O. -/
def oracleC (f : ℝ → ℝ) : ℝ := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)

theorem priceG_oracle (f : ℝ → ℝ) : priceG f 0 = oracleC f := priceG_free f


/-- The derivative does not vanish almost everywhere, unless the density is uniform. -/
theorem slope_ne (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ¬ ∀ᵐ x ∂unitVol, deriv f x = 0 := fun h0 => by
  refine (Threshold.sharp_pos h hne).ne' ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_eq_zero_of_ae, mul_zero]
  filter_upwards [h0] with x hx
  simp [hx]

theorem slopeInt_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : 0 < slopeInt f := by
  refine (slopeInt_nonneg f).lt_of_ne fun h1 => slope_ne h hne ?_
  rw [slopeInt_unit] at h1
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity)
    (slope_rpow h.dens)).1 h1.symm
  filter_upwards [h2, GridGeneral.ext_ae f] with x h3 h4
  have h5 : |slopeOf f x|^(2/3:ℝ) = 0 := h3
  rw [Real.rpow_eq_zero (abs_nonneg _) (by norm_num), abs_eq_zero] at h5
  rw [← h4.2]; exact h5

theorem budgetQ_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : 0 < budgetQ f := by
  refine pos_iff_ne_zero.2 fun h1 => slope_ne h hne ?_
  rw [budgetQ_eq h, lintegral_eq_zero_iff' (qDens_ae h)] at h1
  filter_upwards [h1, ScoreWeight.h1_ae h] with x h2 h3
  have h4 : ENNReal.ofReal (qDens f x) = 0 := h2
  rw [ENNReal.ofReal_eq_zero] at h4
  rcases h3.1.eq_or_lt with h5 | h5
  · exact abs_eq_zero.1 (h3.2 h5.symm)
  · by_contra h6
    have h7 := abs_pos.2 h6
    have : 0 < qDens f x := by unfold qDens; positivity
    linarith

/-- The oracle's constant is never reached with a finite budget. -/
theorem budget_gt (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l) :
    oracleC f < budgetG f l := by
  obtain ⟨c, K, hc, h1, -⟩ := priceP_order
  obtain ⟨M, hM, hMQ⟩ : ∃ M : ℝ, 0 < M ∧ ENNReal.ofReal M < budgetQ f := by
    obtain ⟨q, h2, h3⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (budgetQ_pos h hne)
    exact ⟨q, by exact_mod_cast h2, by simpa using h3⟩
  obtain ⟨m, h2, h3⟩ := ((budget_gain_ge hc.le h1 h hM.le hMQ).and (eventually_ge_atTop l)).exists
  have hm : 0 < m := hl.trans_le h3
  have h4 : 0 < 5^5*(c*M)^6/(6^6*m^5) := by positivity
  have h5 := budgetG_anti h hl hm h3
  unfold oracleC
  linarith

/-- G tends to the oracle's constant as the budget grows. -/
theorem budget_top (h : H1Density f) : Tendsto (budgetG f) atTop (𝓝 (oracleC f)) := by
  rw [← priceG_oracle]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with l hl
    exact ha.trans_le (budgetG_ge_zero h hl)
  have he : 0 < (a - priceG f 0)/2 := by linarith
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousWithinAt_iff.1 (priceG_cont h 0 self_mem_Ici) _ he
  obtain ⟨r, hr, hr0, hrρ⟩ : ∃ r, r = ρ/2 ∧ 0 < r ∧ r < ρ :=
    ⟨_, rfl, half_pos hρ, half_lt_self hρ⟩
  have h2 : ∀ t, 0 ≤ t → t ≤ r → priceG f t - priceG f 0 ≤ (a - priceG f 0)/2 := fun t h3 h4 => by
    have h5 := h1 (x := t) h3 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]; linarith)
    exact (le_abs_self _).trans h5.le
  filter_upwards [eventually_ge_atTop ((a - priceG f 0)/2/r), eventually_gt_atTop 0] with l h3 hl
  rw [div_le_iff₀ hr0] at h3
  have h4 : budgetG f l - oracleC f ≤ (a - priceG f 0)/2 := by
    refine budgetG_gain_le fun t ht => ?_
    rcases le_total t r with h5 | h5
    · linarith [h2 t ht h5, mul_nonneg hl.le ht]
    -- beyond r the chord from 0 bounds the gain
    have ht0 : 0 < t := hr0.trans_le h5
    have h6 := (priceG_concave h).2 (self_mem_Ici (a := (0:ℝ))) (mem_Ici.2 ht)
      (sub_nonneg.2 ((div_le_one ht0).2 h5)) (div_nonneg hr0.le ht) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ ht0.ne'] at h6
    have h7 := h2 r hr0.le le_rfl
    have h8 : r/t * (priceG f t - priceG f 0) ≤ (a - priceG f 0)/2 := by linarith
    have h9 : priceG f t - priceG f 0 ≤ (a - priceG f 0)/2 * (t/r) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht0] at h8
      rw [← mul_div_assoc, le_div_iff₀ hr0]; linarith
    have h10 : (a - priceG f 0)/2 * (t/r) ≤ l*t := by
      rw [← mul_div_assoc, div_le_iff₀ hr0]
      linarith [mul_le_mul_of_nonneg_right h3 ht]
    linarith
  rw [← priceG_oracle] at h4
  linarith

/-- G is unbounded near 0: with few bins the bias dominates. -/
theorem budget_zero (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (budgetG f) (𝓝[>] 0) atTop := by
  obtain ⟨K, hK⟩ := budget_small h
  have h1 : 0 < slopeInt f ^ 3 / 12 := by have := slopeInt_pos h hne; positivity
  have h2 : Tendsto (fun l : ℝ => slopeInt f ^ 3 / 12 * (l⁻¹)^2) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop h1
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [self_mem_nhdsWithin] with l hl
  refine le_of_eq_of_le ?_ (hK l hl).1
  have : l ≠ 0 := (mem_Ioi.1 hl).ne'
  unfold slopeInt
  field_simp

/-- **G is strictly decreasing** unless the density is uniform. -/
theorem budget_strict (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    StrictAntiOn (budgetG f) (Ioi 0) := fun a ha b hb hab => by
  refine (budgetG_anti h ha hb hab.le).lt_of_ne fun h1 => ?_
  -- a convex function that is level on [a,b] does not fall after b
  have h2 : ∀ c, b < c → budgetG f b ≤ budgetG f c := fun c hc => by
    have h3 := (budgetG_convex h).slope_mono_adjacent ha (mem_Ioi.2 ((mem_Ioi.1 hb).trans hc))
      hab hc
    rw [h1, sub_self, zero_div] at h3
    have h4 := (le_div_iff₀ (sub_pos.2 hc)).1 h3
    linarith
  refine (budget_gt h hne hb).not_ge (ge_of_tendsto (budget_top h) ?_)
  filter_upwards [eventually_gt_atTop b] with c hc using h2 c hc

/-- **Every maximizer is positive.** -/
theorem max_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l) (ht : 0 ≤ t)
    (hm : ∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f t - l*t) : 0 < t := by
  refine ht.lt_of_ne fun h1 => (budget_gt h hne hl).ne ?_
  rw [budgetG_eq ht hm, ← h1, mul_zero, sub_zero, priceG_oracle]

/-- **Where the bins are**, for every budget l > 0 and every density that is not uniform. Some price
t > 0 fits to l, and the partitions with about l n^{1/3} bins and nearly the least loss have bins
with density `binDens f t` n^{1/3}. This density has total mass l. -/
theorem bins_place_all (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l) :
    ∃ t : ℝ, 0 < t ∧ budgetG f l = priceG f t - l*t ∧ ∫ x in (0:ℝ)..1, binDens f t x = l ∧
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      Sure f fun n X => ∀ B : Bins, FreePartition B → (B.card:ℝ) ≤ (l+δ) * (n:ℝ)^(1/3:ℝ) →
        (n:ℝ)^(2/3:ℝ) * histLoss f X B ≤ budgetG f l + δ →
        |((B.filter fun e => u ≤ e.1 ∧ e.1 < v).card : ℝ) -
          (n:ℝ)^(1/3:ℝ) * ∫ x in u..v, binDens f t x| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨t, h0, hm⟩ := priceG_max h hl
  have ht := max_pos h hne hl h0 hm
  exact ⟨t, ht, budgetG_eq h0 hm, binDens_total h ht hm, fun u v hu huv hv ε hε =>
    bins_place h ht hm hu huv hv hε⟩

/-- The budget l with G(l) = O + δ: so many bins per n^{1/3} are needed for a loss within
δ n^{-2/3} of the least loss (`needed_sure`). -/
def needL (f : ℝ → ℝ) (δ : ℝ) : ℝ := sInf {l : ℝ | 0 < l ∧ budgetG f l ≤ oracleC f + δ}

/-- **G(l) = O + δ has exactly one solution**, and it is `needL f δ`. -/
theorem needL_spec (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hδ : 0 < δ) :
    0 < needL f δ ∧ budgetG f (needL f δ) = oracleC f + δ ∧
      ∀ l, 0 < l → budgetG f l = oracleC f + δ → l = needL f δ := by
  obtain ⟨a, h1, ha⟩ := ((budget_zero h hne).eventually_ge_atTop (oracleC f + δ)).and
    self_mem_nhdsWithin |>.exists
  obtain ⟨b, h2, hb⟩ := (((budget_top h).eventually_le_const (show oracleC f < oracleC f + δ by
    linarith)).and (eventually_gt_atTop 0)).exists
  obtain ⟨m, hm, h3⟩ := isPreconnected_Ioi.intermediate_value (mem_Ioi.2 hb) ha (budgetG_cont h)
    ⟨h2, h1⟩
  have h4 : needL f δ = m := by
    refine IsLeast.csInf_eq ⟨⟨hm, h3.le⟩, fun l ⟨h5, h6⟩ => ?_⟩
    by_contra h7
    exact absurd ((budget_strict h hne) h5 hm (not_le.1 h7)) (not_lt.2 (h6.trans h3.ge))
  rw [h4]
  exact ⟨hm, h3, fun l hl h5 => (budget_strict h hne).injOn hl hm (h5.trans h3.symm)⟩

end OracleCount.Tolerance
