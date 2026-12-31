import TautRange.Digits
import IntrinsicBudget.Sharp
import Budget.Main

/-! # The taut string is not the best histogram with O(n^{1/3}) bins

For every l there is one rule computed from the counts of the sample alone that uses at most
l n^{1/3} bins. For each density in the class its constant is less than 1/2.04 times that of the taut
string, as soon as l is large enough for the density. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TautRange
open OracleCount.TautString SharpRisk Information GeneralPilot Budget Intrinsic

/-- **Sample rules with few bins beat the taut string.** H l is one rule for every density. The limit
of its scaled risk is budgetG f l, the limit for the best histogram with as many bins. -/
theorem string_not_best : ∃ H : ℝ → (n : ℕ) → Samples n → Bins,
    (∀ l, 0 < l → ∀ n X, FreePartition (H l n X) ∧ (H l n X).card ≤ max 1 ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊) ∧
    ∀ f, H1Density f → PiecewiseMonotone f → (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → ∀ᶠ l : ℝ in atTop,
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (H l n X) ∂sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
      2.04 * budgetG f l < tautG * roughness f := by
  classical
  refine ⟨fun l => if h : 0 < l then (Dyadic.attainment h).choose else fun _ _ => ∅,
    fun l hl => ?_, fun f hf hm hne => ?_⟩
  · simp only [hl, dite_true]
    exact (Dyadic.attainment hl).choose_spec.2.1
  obtain ⟨k, t, ht, h0, h1, hp⟩ := hm
  have hQ := budgetQ_of_pieces hf ht h0 h1 hp
  obtain ⟨c, K, -, hb⟩ := budget_order
  have h2 := (hb f hf hne hQ).2
  set J := ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) with hJd
  have hJ : 0 < J := J_pos hf hne
  have hgap : 0 < tautG * J - 2.04*sharpC*J := by
    rw [← sub_mul]; exact mul_pos (sub_pos.2 tautG_ratio.1) hJ
  have hlim : Tendsto (fun l : ℝ => 2.04 * (K * (budgetQ f).toReal^6 / l^5)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop (α := ℝ) (n := 5) (by norm_num)).const_div_atTop
      (K * (budgetQ f).toReal^6)).const_mul 2.04
  filter_upwards [hlim.eventually_lt_const hgap, eventually_gt_atTop 0] with l h3 hl
  constructor
  · simp only [hl, dite_true]
    exact ((Dyadic.attainment hl).choose_spec.2.2 f hf).2.1
  · have h4 := h2 l hl
    change _ < tautG * J
    linarith

end OracleCount.TautRange
