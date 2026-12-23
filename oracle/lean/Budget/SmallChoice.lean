module

public import Budget.SmallCell
public import Threshold.PinVal
public import AlmostSure.Hoeffding
import Mathlib.Tactic

/-! # The least value with a price, and a measurable near minimizer

For the linear density the least value with a price is a measurable function of the sample, it is
bounded for each n, and there is a near minimizer that is chosen from countably many partitions. So
every property of this near minimizer is a measurable event. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure Threshold

variable {n : ℕ} {s δ : ℝ} {P : Bins}

/-- The least value for the linear density with a price s per bin. -/
def least (s : ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ := pinVal lin n s 0 1 (draw n X)

theorem val_sum (s : ℝ) (n : ℕ) (w : Batch) (P : Bins) :
    ∑ e ∈ P, (binCost lin n w e + s) = val s n w P := by
  rw [val, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem least_le (hs : 0 ≤ s) (X : Fin n → ℝ) (hP : PartOn 0 1 P) :
    least s n X ≤ val s n (draw n X) P := by
  rw [← val_sum]; exact pinVal_le lin n hs _ hP

theorem least_nonneg (hs : 0 ≤ s) (X : Fin n → ℝ) : 0 ≤ least s n X :=
  pinVal_nonneg lin n hs one_pos _

/-- n times the loss of a partition for the linear density. -/
theorem val_loss (s : ℝ) (hn : 0 < n) (X : Fin n → ℝ) (hP : PartOn 0 1 P) :
    val s n (draw n X) P = n*histLoss density X P + s*P.card := by
  rw [val, cost_eq lin_dens.cont hn X (PartOn.free.mp hP), GeneralPilot.histLoss_ext]

theorem least_priced (hn : 0 < n) (X : Fin n → ℝ) : pricedLoss density s X = least s n X := by
  unfold pricedLoss least pinVal
  have e : {B : Bins // FreePartition B} = {B : Bins // PartOn 0 1 B} := by
    congr 1; ext B; rw [PartOn.free]
  refine Equiv.iInf_congr (Equiv.cast e) fun B => ?_
  have e2 : ((Equiv.cast e B).1 : Bins) = B.1 := by
    have h1 : ∀ (p q : Bins → Prop) (h : p = q) (x : {B // p B}),
        (cast (by rw [h]) x : {B // q B}).1 = x.1 := by rintro p q rfl x; rfl
    exact h1 _ _ (by ext B; rw [PartOn.free]) B
  rw [e2, val_sum, val_loss s hn X (PartOn.free.mpr B.2)]

theorem least_measurable (hn : 0 < n) (hs : 0 ≤ s) : Measurable (least s n) :=
  (region_measurable (pinVal_measurable lin_dens.cont hn hs one_pos)).comp (measurable_draw n)

/-- One bin. -/
theorem least_bound (hn : 0 < n) (hs : 0 ≤ s) (X : Fin n → ℝ) : least s n X ≤ 9*n + s := by
  refine (least_le hs X (PartOn.single one_pos)).trans ?_
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [val, Finset.sum_singleton, lin_cost le_rfl zero_le_one le_rfl, Finset.card_singleton]
  have h1 : (cnt (draw n X) 0 1:ℝ) ≤ n := by exact_mod_cast cnt_le (draw n X) 0 1
  set k := (cnt (draw n X) 0 1:ℝ)/(n*(1-0)) with hk
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k ≤ 1 := by rw [hk, div_le_one (by linarith)]; linarith
  have h2 : ((1+1/2-k)^3 - (0+1/2-k)^3)/3 ≤ 9 := by nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hk1)]
  have := mul_le_mul_of_nonneg_left h2 hn'.le
  push_cast
  linarith

theorem least_integrable (hn : 0 < n) (hs : 0 ≤ s) :
    Integrable (least s n) (iidLaw (densLaw lin) n) := by
  have := lin_dens.prob
  refine Integrable.of_bound (least_measurable hn hs).aestronglyMeasurable (9*n+s)
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (least_nonneg hs X)]
  exact least_bound hn hs X

/-- **A measurable near minimizer.** -/
theorem exists_choice (hn : 0 < n) (hs : 0 ≤ s) (hδ : 0 < δ) : ∃ B : (Fin n → ℝ) → Bins,
    (∀ X, PartOn 0 1 (B X)) ∧ (∀ X, val s n (draw n X) (B X) ≤ least s n X + δ) ∧
    ∀ S : Set Bins, MeasurableSet {X | B X ∈ S} := by
  classical
  have hex (X : Fin n → ℝ) : ∃ P ∈ pinRatBins 0 1, PartOn 0 1 P ∧
      val s n (draw n X) P < least s n X + δ := by
    obtain ⟨P, h1, h2, h3⟩ := (pinVal_lt (w := draw n X) lin_dens.cont hn hs one_pos).mp
      (show pinVal lin n s 0 1 (draw n X) < least s n X + δ by
        change least s n X < _; linarith)
    exact ⟨P, h1, h2, by rwa [val_sum] at h3⟩
  obtain ⟨P₀, h0, -⟩ := hex 0
  obtain ⟨e, he⟩ := (pinRatBins_countable 0 1).exists_eq_range ⟨P₀, h0⟩
  have hex' (X : Fin n → ℝ) : ∃ k, PartOn 0 1 (e k) ∧
      val s n (draw n X) (e k) < least s n X + δ := by
    obtain ⟨P, h1, h2⟩ := hex X
    rw [he] at h1
    obtain ⟨k, rfl⟩ := h1
    exact ⟨k, h2⟩
  have hm (k : ℕ) : MeasurableSet {X : Fin n → ℝ | PartOn 0 1 (e k) ∧
      val s n (draw n X) (e k) < least s n X + δ} := by
    by_cases hP : PartOn 0 1 (e k)
    · simp only [hP, true_and]
      refine measurableSet_lt ?_ ((least_measurable hn hs).add_const δ)
      unfold val
      refine (Finset.measurable_sum _ fun d hd => ?_).add_const _
      have h1 : Measurable[AlmostSure.regionField 0 1] fun w => binCost lin n w d := by
        let _ : MeasurableSpace Batch := AlmostSure.regionField 0 1
        exact binCost_measurable (W := id) (fun l r hl hr => cnt_region hl hr) lin n
          (hP.proper d hd).1 (hP.proper d hd).2.2
      exact (region_measurable h1).comp (measurable_draw n)
    · simp only [hP, false_and]; exact .empty
  refine ⟨fun X => e (Nat.find (hex' X)), fun X => (Nat.find_spec (hex' X)).1,
    fun X => (Nat.find_spec (hex' X)).2.le, fun S => ?_⟩
  exact measurable_find hex' hm (show MeasurableSet (e ⁻¹' S) from .of_discrete)

/-- The number of bins of a near minimizer for the price 2t. -/
theorem choice_card {t : ℝ} (ht : 0 < t) (X : Fin n → ℝ) (hP : PartOn 0 1 P)
    (h : val (2*t) n (draw n X) P ≤ least (2*t) n X + δ) :
    t*P.card ≤ least (2*t) n X - least t n X + δ := by
  have h1 := least_le ht.le X hP
  simp only [val] at h h1
  linarith

end OracleCount.Budget
