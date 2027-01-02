module

public import PseudoRegular.StageD
public import Budget.Duality
import Mathlib.Tactic

/-! # At most so many bins, at most so many runs: cases of one theorem

`Budget.budget_of_prices` goes from limits at every price to limits at every budget. It holds along any
filter. Here the filter says "for all samples outside sets whose probability tends to zero"
(`likely`). The two cases differ only in the count and in the price curve:

* `bins_case`: at most K bins, K/n^(1/3) → ν. The limit is `budgetG f ν`.
* `runs_case`: at most K runs, K/n^(1/3) → ν. The limit is `capG f ν`. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot AlmostSure

variable {f : ℝ → ℝ} {ν : ℝ} {K : ℕ → ℕ}

/-- All samples of all sizes. -/
abbrev Samples := Σ n : ℕ, (Fin n → ℝ)

/-- Sets of samples whose probability tends to one. -/
def likely (f : ℝ → ℝ) : Filter Samples where
  sets := {S | Tendsto (fun n => sampleLaw f n {X | (⟨n, X⟩ : Samples) ∉ S}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := fun {S S'} hS h => tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hS (fun _ => zero_le) fun _ => measure_mono fun _ hX h' => hX (h h')
  inter_sets := fun {S S'} hS hS' => by
    have h1 := hS.add hS'
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
    exact not_and_or.1 hX

/-- A limit along `likely` is a limit in probability. -/
theorem likely_iff {Y : ∀ n, (Fin n → ℝ) → ℝ} {y : ℝ} :
    Tendsto (fun ω : Samples => Y ω.1 ω.2) (likely f) (𝓝 y) ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => sampleLaw f n {X | ε ≤ |Y n X - y|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ => ?_
  change Tendsto (fun n => sampleLaw f n {X | ¬ dist (Y n X) y < ε}) atTop (𝓝 0) ↔ _
  simp only [Real.dist_eq, not_lt]

/-- The size of the sample tends to infinity. -/
theorem likely_size (f : ℝ → ℝ) : Tendsto (fun ω : Samples => ω.1) (likely f) atTop := by
  refine tendsto_atTop.2 fun m => ?_
  change Tendsto (fun n => sampleLaw f n {X | ¬ m ≤ n}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  simp [hn]

theorem likely_of_sure {P : ∀ n, (Fin n → ℝ) → Prop} (h : H1Density f) (hP : Sure f P) :
    ∀ᶠ ω : Samples in likely f, P ω.1 ω.2 := by
  have := h.prob
  obtain ⟨C, hC⟩ := hP
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (C / (n:ℝ)^2)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => C / (n:ℝ)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    simpa using ENNReal.tendsto_ofReal this
  change Tendsto (fun n => sampleLaw f n {X | ¬ P n X}) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hC] with n ⟨E, _, h2, h3⟩
  have h4 : {X | ¬ P n X} ⊆ Eᶜ := fun X hX hE => hX (h3 X hE)
  refine (measure_mono h4).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h2

theorem likely_of_l1 {Y : ∀ n, (Fin n → ℝ) → ℝ} {y : ℝ}
    (hi : ∀ n, 0 < n → Integrable (Y n) (sampleLaw f n)) (h : H1Density f)
    (hl : Tendsto (fun n => ∫ X, |Y n X - y| ∂sampleLaw f n) atTop (𝓝 0)) :
    Tendsto (fun ω : Samples => Y ω.1 ω.2) (likely f) (𝓝 y) := by
  have := h.prob
  refine likely_iff.2 fun ε hε => ?_
  have h1 : Tendsto (fun n => ENNReal.ofReal ((∫ X, |Y n X - y| ∂sampleLaw f n) / ε)) atTop
      (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hl.div_const ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw f n)
    (ae_of_all _ fun X => abs_nonneg (Y n X - y)) ((hi n hn).sub (integrable_const y)).abs ε
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hε).2 h2)

/-- **One theorem for bins and runs.** Let N be any count with values in the natural numbers. If the
best value of n L + t N, divided by n^(1/3), tends to G(t) in probability for every t ≥ 0, and G has
no corners, then n^(2/3) times the least L with N ≤ K, K/n^(1/3) → ν > 0, tends in probability to
sup over t ≥ 0 of G(t) - ν t. -/
theorem count_budget {N : Bins → ℕ} {G : ℝ → ℝ}
    (hlim : ∀ t, 0 ≤ t → Tendsto (fun ω : Samples =>
      (⨅ B : {B // FreePartition B}, (ω.1 * histLoss f ω.2 B + t * N B)) / scale ω.1)
        (likely f) (𝓝 (G t)))
    (hG : ∀ l, 0 < l → ∃ t, Budget.BestPrice G l t) (hν : 0 < ν) (hK : CriticalRatio K ν) :
    Tendsto (fun ω : Samples => (ω.1:ℝ)^(2/3:ℝ) *
      ⨅ B : {B // FreePartition B ∧ N B ≤ K ω.1}, histLoss f ω.2 B) (likely f)
        (𝓝 (Budget.dual G ν)) := by
  have : Nonempty {B // FreePartition B} := ⟨⟨_, Budget.one_bin_free⟩⟩
  have hpos : ∀ᶠ ω : Samples in likely f, 0 < ω.1 := (likely_size f).eventually_gt_atTop 0
  have h1 := Budget.budget_of_prices (F := likely f) (ι := {B // FreePartition B}) (G := G) (ν := ν)
    (a := fun ω B => (ω.1:ℝ)^(2/3:ℝ) * histLoss f ω.2 B) (N := fun ω B => N B / scale ω.1)
    (κ := fun ω => K ω.1 / scale ω.1)
    (fun ω B => mul_nonneg (by positivity) (histLoss_nonneg _ _ _))
    (fun ω B => div_nonneg (Nat.cast_nonneg _) (by unfold scale; positivity))
    (fun t ht => ?_) hG hν (hK.comp (likely_size f))
  · refine h1.congr' ?_
    filter_upwards [hpos] with ω hn
    rw [Real.mul_iInf_of_nonneg (by positivity)]
    have hs := scale_pos hn
    refine Equiv.iInf_congr ⟨fun B => ⟨B.1.1, B.1.2, ?_⟩, fun B => ⟨⟨B.1, B.2.1⟩, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩ fun B => rfl
    · exact Nat.cast_le.1 ((div_le_div_iff_of_pos_right hs).1 B.2)
    · exact (div_le_div_iff_of_pos_right hs).2 (Nat.cast_le.2 B.2.2)
  · refine (hlim t ht).congr' ?_
    filter_upwards [hpos] with ω hn
    have hs := scale_pos hn
    rw [div_eq_inv_mul, Real.mul_iInf_of_nonneg (by positivity)]
    refine iInf_congr fun B => ?_
    have h2 := scale_cube ω.1
    rw [← scale_sq]
    field_simp
    linear_combination (-histLoss f ω.2 B) * h2

theorem bins_likely (h : H1Density f) (hν : 0 < ν) (hK : CriticalRatio K ν) :
    Tendsto (fun ω : Samples => (ω.1:ℝ)^(2/3:ℝ) * Budget.budgetLoss f ω.2 (K ω.1)) (likely f)
      (𝓝 (Budget.budgetG f ν)) := by
  refine count_budget (N := Finset.card) (G := Budget.priceG f) (fun t ht => ?_)
    (fun l hl => Budget.bins_bestPrice h hl) hν hK
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  filter_upwards [likely_of_sure h ((Budget.priced_tendsto h ht).2 (δ/2) (half_pos hδ)),
    (likely_size f).eventually_gt_atTop 0] with ω h2 hn
  have hs := scale_pos hn
  change |Budget.pricedLoss f t ω.2 - _ * scale ω.1| ≤ _ * scale ω.1 at h2
  change |Budget.pricedLoss f t ω.2 / scale ω.1 - _| < δ
  rw [div_sub' hs.ne', abs_div, abs_of_pos hs, div_lt_iff₀ hs, mul_comm (scale _)]
  exact h2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ) hs)

theorem runs_likely (h : H1Density f) (hν : 0 < ν) (hK : CriticalRatio K ν) :
    Tendsto (fun ω : Samples => (ω.1:ℝ)^(2/3:ℝ) * runLoss f ω.2 (K ω.1)) (likely f)
      (𝓝 (capG f ν)) :=
  count_budget (N := runs) (G := runG f)
    (fun t ht => likely_of_l1 (Y := fun n X => runPricedLoss f t X / scale n)
      (fun n hn => (runPricedLoss_int h ht hn).div_const _) h (priced_sample_l1 h ht))
    (fun l hl => runs_bestPrice h hl) hν hK

theorem prob_of_likely (Y : ∀ n, (Fin n → ℝ) → ℝ) {y : ℝ}
    (h : Tendsto (fun ω : Samples => Y ω.1 ω.2) (likely f) (𝓝 y)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n {X | ε ≤ |Y n X - y|}) atTop (𝓝 0) := likely_iff.1 h ε hε

/-- **At most K bins**, K/n^(1/3) → ν > 0: the limit in probability. -/
theorem bins_case (h : H1Density f) (hν : 0 < ν) (hK : CriticalRatio K ν) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => sampleLaw f n {X : Fin n → ℝ |
      ε ≤ |(n:ℝ)^(2/3:ℝ) * Budget.budgetLoss f X (K n) - Budget.budgetG f ν|}) atTop (𝓝 0) := by
  let Y (n : ℕ) (X : Fin n → ℝ) : ℝ := (n:ℝ)^(2/3:ℝ) * Budget.budgetLoss f X (K n)
  have h1 : Tendsto (fun ω : Samples => Y ω.1 ω.2) (likely f) _ := bins_likely h hν hK
  exact prob_of_likely Y h1 ε hε

/-- **At most K runs**, K/n^(1/3) → ν > 0: the limit in probability. -/
theorem runs_case (h : H1Density f) (hν : 0 < ν) (hK : CriticalRatio K ν) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => sampleLaw f n {X : Fin n → ℝ |
      ε ≤ |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - capG f ν|}) atTop (𝓝 0) := by
  let Y (n : ℕ) (X : Fin n → ℝ) : ℝ := (n:ℝ)^(2/3:ℝ) * runLoss f X (K n)
  have h1 : Tendsto (fun ω : Samples => Y ω.1 ω.2) (likely f) _ := runs_likely h hν hK
  exact prob_of_likely Y h1 ε hε

end OracleCount.PseudoRegular
