import Survey.Basic
import Penalised.FastEventMeas
import Penalised.FastEstimator
import ClassRule.Basic

/-! # Fitting with a price per bin: the definitions

A rule takes the partition with the best score minus a price for the bins, among all with bins of width at least
w. `priceRule_exists` shows that such rules exist. The statements are in `Survey/WidthPrice.lean`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
variable {n : ℕ} {f : ℝ → ℝ} {B : Bins}

/-! ## The rule -/

/-- The height of the histogram on the bin e. -/
def height (X : Sample n) (e : ℝ × ℝ) : ℝ := count X e / n / (e.2 - e.1)

/-- The function that defines the score of power α. For α = 1 it is y² - y, for α = 0 it is 2 y log y. -/
def scoreOf (α y : ℝ) : ℝ := if α = 0 then 2 * (y * Real.log y) else 2 * (y^(1+α) - y) / (α * (1+α))

/-- The score of a histogram minus the price: n ∑ |e| φ(H_e) - price ∑ H_e^α (1 - N_e/n), where H_e is the
height and N_e the number of observations in e. For α = 1 this is least squares. For α = 0 it is twice the log
likelihood minus price times the number of bins, plus a constant. -/
def priced (α price : ℝ) (X : Sample n) (B : Bins) : ℝ :=
  n * ∑ e ∈ B, (e.2 - e.1) * scoreOf α (height X e) -
    price * ∑ e ∈ B, height X e^α * (1 - count X e / n)

/-- Partitions with bins of width at least w. -/
def wideBins (w : ℝ) : Set Bins := {B | IsPartition B ∧ ∀ e ∈ B, w ≤ e.2 - e.1}

/-- The rule takes a partition with bins of width at least w n. Its score minus price is within τ n of the best
such partition, for large n and almost every sample. -/
structure PriceRule (f : ℝ → ℝ) (α : ℝ) (w price τ : ℕ → ℝ) (B : ∀ n, Sample n → Bins) : Prop where
  rule : IsRule B
  near : ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, B n X ∈ wideBins (w n) ∧
    ∀ D ∈ wideBins (w n), priced α (price n) X D ≤ priced α (price n) X (B n X) + τ n

/-! ## The same definitions in the libraries -/

theorem samples_iid (f : ℝ → ℝ) (n : ℕ) : samples f n = iidLaw (densLaw f) n := samples_eq f n

theorem priced_eq (α price : ℝ) (X : Sample n) (B : Bins) :
    priced α price X B = Penalised.Extreme.Fast.criterion α price X B := by
  simp only [priced, height, count_eq]; rfl

theorem near_iff {w τ α price : ℝ} {X : Sample n} : (B ∈ wideBins w ∧ ∀ D ∈ wideBins w,
    priced α price X D ≤ priced α price X B + τ) ↔
      Penalised.NearMax w τ (Penalised.Extreme.Fast.criterion α price X) B := by
  simp only [priced_eq]
  have h (D : Bins) : D ∈ wideBins w ↔ Penalised.Valid w D := and_congr_left' isPartition_iff
  exact ⟨fun h1 => ⟨(h B).mp h1.1, fun D hD => h1.2 D ((h D).mpr hD)⟩,
    fun h1 => ⟨(h B).mpr h1.valid, fun D hD => h1.bound D ((h D).mp hD)⟩⟩

theorem IsRule.observable {B : ∀ n, Sample n → Bins} (h : IsRule B) (n : ℕ) (μ : Measure (Sample n)) :
    Penalised.Extreme.Fast.EventMeas.Observable (B n) μ := by
  refine ⟨B n, .rfl, ?_⟩
  have e : {q : Sample n × (ℝ × ℝ) | q.2 ∈ B n q.1} =
      ⋃ b ∈ range (B n), {X | B n X = b} ×ˢ (b : Set (ℝ × ℝ)) := by
    ext ⟨X, e⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, exists_prop, Finset.mem_coe]
    exact ⟨fun h1 => ⟨_, ⟨X, rfl⟩, rfl, h1⟩, fun ⟨b, _, h1, h2⟩ => h1 ▸ h2⟩
  rw [e]
  exact .biUnion (h.countable n) fun b _ => (h.event n b).prod b.finite_toSet.measurableSet

theorem IsRule.loss_measurable (hf : Density f) {B : ∀ n, Sample n → Bins} (hB : IsRule B) (n : ℕ) :
    Measurable fun X => histLoss f X (B n X) :=
  ((isRule_iff.mp hB).2 n).measurable_comp (measurable_histLoss_fixed (ClassRule.h1_cont hf.h1))

/-- Rules that depend on the sample only exist for every power, width and nonnegative price. They work for
every sample, not only for almost every one. -/
theorem priceRule_exists {α : ℝ} (hα : 0 ≤ α) {w price : ℕ → ℝ} (hw : ∀ᶠ n in atTop, 0 < w n ∧ w n ≤ 1)
    (hp : ∀ᶠ n in atTop, 0 ≤ price n) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
      ∀ᶠ n in atTop, ∀ X, B n X ∈ wideBins (w n) ∧
        ∀ D ∈ wideBins (w n), priced α (price n) X D ≤ priced α (price n) X (B n X) + 1 := by
  classical
  have key (n : ℕ) : ∃ T : Sample n → Bins, (∀ X, IsPartition (T X)) ∧ Penalised.Coded T ∧
      ((0 < w n ∧ w n ≤ 1) ∧ 0 ≤ price n → ∀ X,
        Penalised.NearMax (w n) 1 (Penalised.Extreme.Fast.criterion α (price n) X) (T X)) := by
    by_cases h : (0 < w n ∧ w n ≤ 1) ∧ 0 ≤ price n
    · obtain ⟨T, h1, h2⟩ := Penalised.Extreme.Fast.exists_power_fit n hα h.1.1 h.1.2 h.2 zero_lt_one
      exact ⟨T, fun X => isPartition_iff.mpr (h2 X).valid.1, h1, fun _ => h2⟩
    · refine ⟨fun _ => {(0,1)}, fun _ => isPartition_iff.mpr (unit_partition (G := 1) (by decide)).free,
        ⟨fun _ => {(0,1)}, fun _ => 0, measurable_const, fun _ => rfl⟩, fun h' => absurd h' h⟩
  choose T h1 h2 h3 using key
  refine ⟨T, ⟨h1, fun n => ?_, fun n b => ?_⟩, ?_⟩
  · obtain ⟨grid, index, -, h⟩ := h2 n
    exact (countable_range grid).mono (range_subset_iff.mpr fun X => by rw [h X]; exact mem_range_self _)
  · obtain ⟨grid, index, hi, h⟩ := h2 n
    simp only [h]
    exact hi (.of_discrete (s := {i | grid i = b}))
  · filter_upwards [hw, hp] with n h4 h5 X using near_iff.mpr (h3 n ⟨h4, h5⟩ X)

end Survey
