module

public import Budget.LimitMeas
public import GeneralPilot.Rule

/-! Measurable near minimization over empirical histograms with a hard cap.
The cap counts all intervals, including empty ones. The comparison ranges
over real knots even though the rule itself has countable range. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.BudgetPilot
open GeneralPilot Budget

variable {n K : ℕ} {g : (Fin n → ℝ) → ℝ → ℝ} {τ : ℝ}

/-- The pilot and the empirical heights use the same observations. -/
structure Near (p : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (K : ℕ) (τ : ℝ) : Prop where
  free : FreePartition B
  cap : B.card ≤ K
  fit : histLoss p X B ≤ budgetLoss p X K + τ

theorem measurable_pilot_budget (hn : 0 < n) (hK : 0 < K) (hg : L2Pilot g)
    (hc : ∀ X, Continuous (g X)) :
    Measurable fun X => budgetLoss (g X) X K := by
  refine measurable_of_Iio fun y => ?_
  have h : (fun X => budgetLoss (g X) X K) ⁻¹' Iio y =
      ⋃ B ∈ Threshold.pinRatBins 0 1,
        {X | (FreePartition B ∧ B.card ≤ K) ∧ histLoss (g X) X B < y} := by
    ext X
    simp only [mem_preimage, mem_Iio, budget_lt (hc X) hn hK,
      mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [h]
  refine MeasurableSet.biUnion (Threshold.pinRatBins_countable 0 1) fun B _ => ?_
  by_cases hB : FreePartition B ∧ B.card ≤ K
  · simp only [hB, and_self, true_and]
    exact measurableSet_lt (GeneralPilot.measurable_histLoss hg.meas B) measurable_const
  · simp only [hB, false_and]
    exact MeasurableSet.empty

/-- Select the first sufficiently good admissible partition in a fixed
enumeration. No selector for a minimizer over real knots is required. -/
theorem exists_fit (hn : 0 < n) (hK : 0 < K) (hg : L2Pilot g)
    (hc : ∀ X, Continuous (g X)) (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ ∀ X, Near (g X) X (B X) K τ := by
  classical
  let S := {B ∈ Threshold.pinRatBins 0 1 | FreePartition B ∧ B.card ≤ K}
  have hS : S.Countable := (Threshold.pinRatBins_countable 0 1).mono fun _ h => h.1
  have h (X : Fin n → ℝ) : ∃ B ∈ S, histLoss (g X) X B < budgetLoss (g X) X K + τ := by
    obtain ⟨B,hB,hcap,hlt⟩ := (budget_lt (hc X) hn hK X).mp (lt_add_of_pos_right _ hτ)
    exact ⟨B, ⟨hB,hcap⟩, hlt⟩
  have hne : S.Nonempty := by
    obtain ⟨B,hB,_⟩ := h 0
    exact ⟨B,hB⟩
  have : Nonempty S := hne.to_subtype
  have : Countable S := hS.to_subtype
  obtain ⟨u,hu⟩ := exists_surjective_nat S
  have hex (X : Fin n → ℝ) : ∃ k, histLoss (g X) X (u k).val < budgetLoss (g X) X K + τ := by
    obtain ⟨B,hB,hlt⟩ := h X
    obtain ⟨k,hk⟩ := hu ⟨B,hB⟩
    exact ⟨k, by rw [hk]; exact hlt⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    measurableSet_lt (GeneralPilot.measurable_histLoss hg.meas _)
      ((measurable_pilot_budget hn hK hg hc).add_const τ)
  let B := fun X => (u (Nat.find (hex X))).val
  refine ⟨B, ⟨hS.mono ?_, fun b => ?_⟩, fun X => ?_⟩
  · rintro _ ⟨X,rfl⟩
    exact (u (Nat.find (hex X))).property
  · exact hN (MeasurableSet.of_discrete (s := {k | (u k).val = b}))
  · exact ⟨(u (Nat.find (hex X))).property.2.1, (u (Nat.find (hex X))).property.2.2, (Nat.find_spec (hex X)).le⟩

abbrev Rule := ∀ n : ℕ, ℕ → (Fin n → ℝ) → Bins
abbrev Pilot := ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ

/-- One pilot for the whole family. Only positive sample sizes and budgets
require a feasible fit. -/
structure Fits (p : Pilot) (B : Rule) (t : ℕ → ℝ) : Prop where
  countable : ∀ n K, CountableRule (B n K)
  near : ∀ n K, 0 < n → 0 < K → ∀ X, Near (p n X) X (B n K X) K (t n)

theorem exists_fits {p : Pilot} {t : ℕ → ℝ} (hg : ∀ n, L2Pilot (p n))
    (hc : ∀ n X, Continuous (p n X)) (ht : ∀ n, 0 < t n) :
    ∃ B : Rule, Fits p B t := by
  have aux (n K : ℕ) : ∃ b : (Fin n → ℝ) → Bins, CountableRule b ∧
      (0 < n → 0 < K → ∀ X, Near (p n X) X (b X) K (t n)) := by
    by_cases h : 0 < n ∧ 0 < K
    · obtain ⟨b,hb,hf⟩ := exists_fit h.1 h.2 (hg n) (hc n) (ht n)
      exact ⟨b,hb,fun _ _ => hf⟩
    refine ⟨fun _ => ∅, ⟨?_, fun b => ?_⟩, fun hn hK => (h ⟨hn,hK⟩).elim⟩
    · exact (countable_singleton (∅ : Bins)).mono (by rintro _ ⟨_,rfl⟩; exact rfl)
    · by_cases hb : (∅ : Bins) = b <;> simp [hb]
  choose B hB hf using aux
  exact ⟨B,hB,hf⟩

end OracleCount.BudgetPilot
