module

public import Budget.PriceMean
import Mathlib.Tactic

/-! # The budget loss is measurable

A partition can be moved to knots in a countable set. This does not add bins and changes the loss
little. So countably many partitions are enough, as for `Threshold.pinVal`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure

variable {f : ℝ → ℝ} {n K : ℕ}

theorem budget_bdd (f : ℝ → ℝ) (X : Fin n → ℝ) (K : ℕ) :
    BddBelow (range fun B : {B : Bins // FreePartition B ∧ B.card ≤ K} => histLoss f X B) :=
  ⟨0, forall_mem_range.2 fun B => histLoss_nonneg f X B.1⟩

theorem budgetLoss_le (f : ℝ → ℝ) (X : Fin n → ℝ) {B : Bins} (hB : FreePartition B)
    (hK : B.card ≤ K) : budgetLoss f X K ≤ histLoss f X B :=
  ciInf_le (budget_bdd f X K) ⟨B, hB, hK⟩

theorem budgetLoss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (K : ℕ) : 0 ≤ budgetLoss f X K :=
  Real.iInf_nonneg fun B => histLoss_nonneg f X B.1

theorem one_bin_free : FreePartition {((0:ℝ),(1:ℝ))} := PartOn.free.mp (.single one_pos)

theorem budget_nonempty (hK : 0 < K) : Nonempty {B : Bins // FreePartition B ∧ B.card ≤ K} :=
  ⟨⟨_, one_bin_free, by rw [Finset.card_singleton]; exact hK⟩⟩

/-- Without bins the infimum is over the empty set, so it is 0. -/
theorem budgetLoss_zero (f : ℝ → ℝ) (X : Fin n → ℝ) : budgetLoss f X 0 = 0 := by
  have : IsEmpty {B : Bins // FreePartition B ∧ B.card ≤ 0} := by
    refine ⟨fun ⟨B, hB, h⟩ => ?_⟩
    obtain ⟨e, he, -⟩ := hB.covers 0 ⟨le_rfl, one_pos⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp h)] at he
    exact Finset.notMem_empty _ he
  exact Real.iInf_of_isEmpty _

theorem budgetLoss_ext (f : ℝ → ℝ) (X : Fin n → ℝ) (K : ℕ) :
    budgetLoss (ext f) X K = budgetLoss f X K := by
  simp only [budgetLoss, histLoss_ext]

/-- Countably many partitions are enough. -/
theorem budget_lt (hf : Continuous f) (hn : 0 < n) (hK : 0 < K) (X : Fin n → ℝ) {y : ℝ} :
    budgetLoss f X K < y ↔ ∃ P ∈ Threshold.pinRatBins 0 1,
      (FreePartition P ∧ P.card ≤ K) ∧ histLoss f X P < y := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have := budget_nonempty hK
  have hc (P : Bins) (hP : FreePartition P) : ∑ e ∈ P, (binCost f n (draw n X) e + 0) =
      n * histLoss f X P := by
    simp only [add_zero]; exact AlmostSure.cost_eq hf hn X hP
  constructor
  · intro h
    obtain ⟨⟨P, hP, hPK⟩, h1⟩ := exists_lt_of_ciInf_lt h
    have h2 : ∑ e ∈ P, (binCost f n (draw n X) e + 0) < n * y := by
      rw [hc P hP]; exact mul_lt_mul_of_pos_left h1 hn'
    obtain ⟨G, h3, h4⟩ := (Threshold.pin_shift hf hn one_pos (PartOn.free.mpr hP) h2).exists
    have h5 := PartOn.free.mp h3
    rw [hc _ h5] at h4
    exact ⟨_, Threshold.move_mem 0 1 G P, ⟨h5, Finset.card_image_le.trans hPK⟩,
      lt_of_mul_lt_mul_left h4 hn'.le⟩
  · rintro ⟨P, -, ⟨hP, hPK⟩, h⟩
    exact (budgetLoss_le f X hP hPK).trans_lt h

theorem measurable_histLoss (hf : Continuous f) (hn : 0 < n) {P : Bins} (hP : FreePartition P) :
    Measurable fun X : Fin n → ℝ => histLoss f X P := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (fun X : Fin n → ℝ => histLoss f X P) =
      fun X => (∑ e ∈ P, binCost f n (draw n X) e) / n := by
    funext X
    rw [AlmostSure.cost_eq hf hn X hP, mul_div_cancel_left₀ _ hn']
  have hP' := PartOn.free.mpr hP
  rw [h1]
  refine (Finset.measurable_sum _ fun e he => ?_).div_const _
  exact binCost_measurable (a := 0) (b := 1) (W := draw n)
    (fun l r hl hr => ((cnt_region hl hr).mono (AlmostSure.region_le _ _) le_rfl).comp
      (measurable_draw n)) f n (hP'.proper e he).1 (hP'.proper e he).2.2

theorem measurable_budgetLoss (h : H1Density f) (hn : 0 < n) (K : ℕ) :
    Measurable fun X : Fin n → ℝ => budgetLoss f X K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [budgetLoss_zero]; exact measurable_const
  have hf := h.dens.cont
  simp only [← budgetLoss_ext f]
  refine measurable_of_Iio fun y => ?_
  have h1 : (fun X : Fin n → ℝ => budgetLoss (ext f) X K) ⁻¹' Iio y =
      ⋃ P ∈ Threshold.pinRatBins 0 1,
        {X | (FreePartition P ∧ P.card ≤ K) ∧ histLoss (ext f) X P < y} := by
    ext X
    simp only [mem_preimage, mem_Iio, budget_lt hf hn hK, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [h1]
  refine .biUnion (Threshold.pinRatBins_countable 0 1) fun P _ => ?_
  by_cases hP : FreePartition P ∧ P.card ≤ K
  · simp only [hP, and_self, true_and]
    exact measurableSet_lt (measurable_histLoss hf hn hP.1) measurable_const
  · simp only [hP, false_and]
    exact .empty

/-- The budget loss is bounded. -/
theorem budgetLoss_bdd (h : H1Density f) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ (X : Fin n → ℝ)
    (K : ℕ), budgetLoss f X K ≤ D := by
  obtain ⟨D, hD0, hD⟩ := one_bin_bdd h
  refine ⟨D, hD0, fun n hn X K => ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rwa [budgetLoss_zero]
  · exact (budgetLoss_le f X one_bin_free (by rw [Finset.card_singleton]; exact hK)).trans
      (hD n hn X)

end OracleCount.Budget
