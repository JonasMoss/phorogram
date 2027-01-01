import Survey.Oracle
import Greedy.FewTheorem
import Greedy.RuleTheorem

/-! # Greedy splitting from several starts

Section 4 of oracle/entries/greedy.md. Split greedily from j equal bins for every j in a list, and pool the cuts. The
model is in Greedy/Pool.lean, and this file uses it unchanged:

* `pool pick js`: all cuts of the greedy trees from the starts js, with the rule `pick j` for the start j.
* `marks`: the boundaries i/j of the starting bins.
* `poolLoss f S`: the least loss of a histogram on [0,1] with all inner cuts in S.
* `oddCount js`: how many different odd parts the numbers in js have. The odd part of 12 is 3. -/

open MeasureTheory Set Filter GreedyStuck
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ}

/-- The pooled cuts are as good as all cuts, to first order. For almost every sample the least loss on the pool is
at most U, for all greedy rules at once and also if more cuts are added. The mean of U is that of the oracle up to
o(n^(-2/3)). -/
def PoolReaches (f : ℝ → ℝ) (js : ℕ → List ℕ) : Prop :=
  ∃ U : ∀ n, Sample n → ℝ, HasRisk f U (C * J f) ∧ HasRisk f (fun n X => U n X - oracle f X) 0 ∧
    ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, ∀ pick, GreedyPool.AllGreedy f (js n) X pick →
      ∀ S, pool pick (js n) ⊆ S → oracle f X ≤ poolLoss f S ∧ poolLoss f S ≤ U n X

theorem poolReaches_iff {b : ℝ} (hb : 0 < b) (hb' : b ≤ 2) (js : ℕ → List ℕ) :
    PoolReaches (GreedyAffine.line b) js ↔
      GreedyPool.ReachesBest (GreedyAffine.line b) js (GreedyMany.coefficient b) := by
  have hf : Density (GreedyAffine.line b) := density_iff.mpr (GreedyAffine.density hb.le hb')
  have hJ : C * J (GreedyAffine.line b) = GreedyMany.coefficient b := by
    have e x : deriv (GreedyAffine.line b) x = b := by
      have : HasDerivAt (GreedyAffine.line b) b x := by
        unfold GreedyAffine.line
        simpa only [mul_one, id] using (((hasDerivAt_id x).sub_const (1/2)).const_mul b).const_add 1
      exact this.deriv
    simp only [J, GreedyMany.coefficient, e, abs_of_pos hb]
    rfl
  have ho := (oracle_loss hf).1.1
  constructor
  · rintro ⟨U, h1, h2, h3⟩
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · simpa only [samples_eq] using h1.1
    · simpa only [samples_eq, oracle_eq] using h3
    · simpa only [samples_eq, hJ] using h1.2
    · simpa only [samples_eq, oracle_eq] using h2.2
  · rintro ⟨U, h1, h2, h3, h4⟩
    refine ⟨U, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simpa only [samples_eq] using h1
    · simpa only [samples_eq, hJ] using h3
    · filter_upwards [h1, ho] with n h5 h6
      rw [← samples_eq] at h5; exact h5.sub h6
    · simpa only [samples_eq, oracle_eq] using h4
    · simpa only [samples_eq, oracle_eq] using h2

/-- **What counts is the number of odd parts.** Let the density be 1 + b (x - 1/2) with 0 < b ≤ 2.

1. For lists of positive starts with maximum o(n^(1/3)), the pooled greedy cuts are as good as all cuts, to first
   order, if and only if the number of different odd parts tends to infinity.
2. With at most K odd parts the pool is worse by at least δ n^(-2/3), outside an event of small probability. This is
   for all greedy rules at once, for all starts up to ρ n^(1/3), and also if the boundaries of the starting bins are
   added to the pool. So one greedy tree is not enough, even if its bad cuts may be deleted. -/
theorem odd_parts {b : ℝ} (hb : 0 < b) (hb' : b ≤ 2) :
    (∀ js : ℕ → List ℕ, (∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j) →
      Tendsto (fun n : ℕ => ((js n).foldr max 0 : ℕ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) →
      (PoolReaches (GreedyAffine.line b) js ↔ Tendsto (fun n => GreedyFew.oddCount (js n)) atTop atTop)) ∧
    ∀ K : ℕ, ∃ δ > 0, ∃ ρ > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      ∀ js : List ℕ, (∀ j ∈ js, 0 < j ∧ j ≤ ρ * (n:ℝ)^(1/3:ℝ)) → GreedyFew.oddCount js ≤ K →
        ∃ Bad : Set (Sample n), (samples (GreedyAffine.line b) n).real Bad ≤ η ∧ ∀ X ∉ Bad, ∀ pick,
          GreedyPool.AllGreedy (GreedyAffine.line b) js X pick →
          ∀ S ⊆ pool pick js ∪ GreedyFew.marks (List.ofFn X) js,
            oracle (GreedyAffine.line b) X + δ * (n:ℝ)^(-(2/3):ℝ) ≤ poolLoss (GreedyAffine.line b) S := by
  refine ⟨fun js h1 h2 => ?_, fun K => ?_⟩
  · rw [poolReaches_iff hb hb']
    exact GreedyFew.reaches_best_iff hb hb' ⟨h1, h2⟩
  · simpa only [samples_eq, oracle_eq] using GreedyFew.few_starts hb hb' K

/-- **One greedy rule for all densities.** There is one measurable rule that computes a histogram H n X from the
sample X alone. It takes a linear spline g with 2^(s X) cells, splits greedily against lines fitted to g on M equal
blocks, pools the cuts and takes a histogram on the pool that is close to g, with a price 1/n per block. This is
`IsGreedyFit`. For every density in H¹[0,1] its risk is that of the oracle, to first order.

The number s X minimizes the cross-validation score of the splines with 1, 2, 4, …, 2^k ≤ n^(1/3) cells. This is
`CrossValidated`. -/
theorem sample_rule : ∃ (s : ∀ n : ℕ, Sample n → Fin (OracleCount.GeneralPilot.top n + 1))
    (M : ∀ n : ℕ, Sample n → ℕ) (H : ∀ n : ℕ, Sample n → ℝ → ℝ), GreedyRule.CrossValidated s ∧ (∀ n, Measurable (M n)) ∧
      (∀ n, Measurable (Function.uncurry (H n))) ∧
      (∀ n, 0 < n → ∀ X, GreedyRule.IsGreedyFit (OracleCount.GeneralPilot.cvSpline n (s n) X) X (M n X) (H n X)) ∧
      ∀ f : ℝ → ℝ, Density f → HasRisk f (fun n X => loss f (H n X)) (C * J f) ∧
        HasRisk f (fun n X => loss f (H n X) - oracle f X) 0 := by
  obtain ⟨s, M, H, h0, h0', h1, h2, h3⟩ := GreedyRule.greedy_rule
  refine ⟨s, M, H, h0, h0', h1, h2, fun f hf => ?_⟩
  obtain ⟨j1, j2, j3, -, -⟩ := h3 f hf.h1
  have ho := (oracle_loss hf).1.1
  rw [← funext (samples_eq f)] at j1 j2 j3
  have hi : ∀ᶠ n in atTop, Integrable (fun X => loss f (H n X)) (samples f n) := j1
  refine ⟨⟨hi, j3⟩, ⟨?_, ?_⟩⟩
  · filter_upwards [hi, ho] with n h5 h6 using h5.sub h6
  · simp only [← oracle_eq] at j2; exact j2

end Survey
