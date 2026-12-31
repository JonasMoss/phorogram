module
public import GridCounts.LocalIntegrated
public import GridCounts.LocalMap
public import GridCounts.LocalCost
import Mathlib.Tactic

/-! # Two Poisson windows independent of a pair of scores

For oracle/notes/ratio-one-general.md, §4, Lemma 4. A finite-sample
bound for every event. Keep the true joint marginal of the scores,
including any dependence between them.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem local_scores {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ} {A B : Set ℝ}
    {Y : ℝ → ScorePair} {m d L M : ℝ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hab : Disjoint A B)
    (hp : P.real (A ∪ B) < 1) (hy : Measurable Y) (hv : ScoreSlides (outsideLaw P (A ∪ B)) Y m d)
    (h1 : ∀ t ∈ A ∪ B, |(Y t).1| ≤ L) (h2 : ∀ t ∈ A ∪ B, |(Y t).2| ≤ L)
    (h1m : MemLp (fun t => (Y t).1) 2 (outsideLaw P (A ∪ B)))
    (h2m : MemLp (fun t => (Y t).2) 2 (outsideLaw P (A ∪ B)))
    (h1e : (∫ t, (Y t).1 ^ 2 ∂outsideLaw P (A ∪ B)) ≤ M)
    (h2e : (∫ t, (Y t).2 ^ 2 ∂outsideLaw P (A ∪ B)) ≤ M) :
    idealGap P n A B (scoreSum Y Finset.univ) (localError n (P.real (A ∪ B)) m d L M) := by
  have := outside_probability P (ha.union hb) hp
  obtain ⟨c,hi,he⟩ := shiftCost_bound (P := P) (m := m) (ha.union hb) hy hd
    h1 h2 h1m h2m h1e h2e n
  have hh := score_proxy hn hm hd ha hb hp hy hv c hi
  have hs := measurable_scoreSum hy (Finset.univ : Finset (Fin n))
  have := (Measure.isProbabilityMeasure_map_iff (μ := iidLaw (outsideLaw P (A ∪ B)) n)
    (hs.add_const c).aemeasurable).mpr inferInstance
  exact fun _ hE => (local_ideal hn ha hb hab hs hh hE).trans he

end OracleCount.GridCone
