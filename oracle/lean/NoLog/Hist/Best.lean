import PrunedTree.Rule
import Survey.PrunedTree

/-! # The tree with the largest sum

`PrunedTree.Rule` for any measurable function s of the sample and the interval: some tree has the largest sum of s over its
cuts, and it can be chosen so that its leaves are a rule and the histogram is measurable. -/

open Set MeasureTheory
open scoped Classical
noncomputable section
namespace NoLog
open OracleCount OracleCount.PrunedTree Survey
open OracleCount.JumpRisk

variable {n : ℕ} {s : Sample n → ℕ × ℕ → ℝ} {T : Finset (ℕ × ℕ)}

/-- The trees with the largest sum. -/
def tops (s : Sample n → ℕ × ℕ → ℝ) (X : Sample n) : Finset (Finset (ℕ × ℕ)) :=
  (trees n).filter fun T => ∀ S ∈ trees n, ∑ i ∈ S, s X i ≤ ∑ i ∈ T, s X i

/-- The first of them in a fixed list. -/
def top (s : Sample n → ℕ × ℕ → ℝ) (X : Sample n) : Finset (ℕ × ℕ) := PrunedTree.first (tops s X)

lemma top_mem (s : Sample n → ℕ × ℕ → ℝ) (X : Sample n) : top s X ∈ tops s X := by
  have h : (tops s X).Nonempty := by
    obtain ⟨T, h1, h2⟩ := Finset.exists_max_image (trees n) (fun T => ∑ i ∈ T, s X i) ⟨∅, mem_trees.mpr (by simp [IsTree])⟩
    exact ⟨T, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
  rw [top, PrunedTree.first, dite_eq_left h]
  exact (Finset.exists_min_image _ Encodable.encode h).choose_spec.1

lemma top_tree (s : Sample n → ℕ × ℕ → ℝ) (X : Sample n) : IsTree n (top s X) :=
  mem_trees.mp (Finset.mem_filter.mp (top_mem s X)).1

lemma top_best (s : Sample n → ℕ × ℕ → ℝ) (X : Sample n) {S : Finset (ℕ × ℕ)} (hS : IsTree n S) :
    ∑ i ∈ S, s X i ≤ ∑ i ∈ top s X, s X i :=
  (Finset.mem_filter.mp (top_mem s X)).2 S (mem_trees.mpr hS)

lemma tops_event (hs : ∀ i, Measurable fun X => s X i) (B : Finset (Finset (ℕ × ℕ))) :
    MeasurableSet {X : Sample n | tops s X = B} := by
  have h1 (T) : MeasurableSet {X : Sample n | T ∈ tops s X} := by
    have e : {X : Sample n | T ∈ tops s X} =
        {_X | T ∈ trees n} ∩ ⋂ S ∈ trees n, {X | ∑ i ∈ S, s X i ≤ ∑ i ∈ T, s X i} := by
      ext X; simp [tops]
    rw [e]
    exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun S _ =>
      measurableSet_le (Finset.measurable_sum _ fun i _ => hs i) (Finset.measurable_sum _ fun i _ => hs i))
  by_cases hB : B ⊆ trees n
  · have e : {X : Sample n | tops s X = B} = ⋂ T ∈ trees n, {X | T ∈ tops s X ↔ T ∈ B} := by
      ext X
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h T _ => by rw [h], fun h => Finset.ext fun T => ?_⟩
      by_cases hT : T ∈ trees n
      · exact h T hT
      · exact ⟨fun h1 => absurd (Finset.mem_filter.mp h1).1 hT, fun h1 => absurd (hB h1) hT⟩
    rw [e]
    exact Finset.measurableSet_biInter _ fun T _ => (h1 T).iff (MeasurableSet.const _)
  · have e : {X : Sample n | tops s X = B} = ∅ :=
      eq_empty_of_forall_notMem fun X hX => hB (by
        rw [← show tops s X = B from hX]; exact Finset.filter_subset _ _)
    rw [e]; exact MeasurableSet.empty

lemma top_event (hs : ∀ i, Measurable fun X => s X i) (T : Finset (ℕ × ℕ)) : MeasurableSet {X : Sample n | top s X = T} := by
  have e : {X : Sample n | top s X = T} =
      ⋃ B ∈ (trees n).powerset.filter (fun B => PrunedTree.first B = T), {X | tops s X = B} := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun h => ⟨_, ⟨Finset.filter_subset _ _, h⟩, rfl⟩, ?_⟩
    rintro ⟨B, ⟨-, h⟩, rfl⟩; exact h
  rw [e]
  exact Finset.measurableSet_biUnion _ fun B _ => tops_event hs B

/-- **The leaves of the best tree are a rule.** -/
theorem best_rule {s : ∀ n, Sample n → ℕ × ℕ → ℝ} (hs : ∀ n i, Measurable fun X => s n X i) :
    IsRule (fun n X => treeBins (top (s n) X)) ∧
    ∀ n, Measurable (Function.uncurry fun (X : Sample n) x => hist X (treeBins (top (s n) X)) x) := by
  refine ⟨isRule_iff.mpr ⟨fun n X => (top_tree _ X).partition, fun n => ⟨?_, fun b => ?_⟩⟩, fun n => ?_⟩
  · refine ((trees n).finite_toSet.image leafBins).countable.mono ?_
    rintro _ ⟨X, rfl⟩
    exact ⟨_, mem_trees.mpr (top_tree _ X), rfl⟩
  · have e : {X : Sample n | treeBins (top (s n) X) = b} =
        ⋃ T ∈ (trees n).filter (fun T => leafBins T = b), {X | top (s n) X = T} := by
      ext X
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_filter]
      refine ⟨fun h => ⟨_, ⟨mem_trees.mpr (top_tree _ X), h⟩, rfl⟩, ?_⟩
      rintro ⟨T, ⟨-, h⟩, h1⟩; rw [h1]; exact h
    rw [e]
    exact Finset.measurableSet_biUnion _ fun T _ => top_event (hs n) T
  · simp only [hist_eq]
    exact measurable_choice (c := top (s n)) (s := trees n) (F := fun T z => OracleCount.histogram z.1 (leafBins T) z.2)
      (fun X => mem_trees.mpr (top_tree _ X)) (top_event (hs n)) fun T => GeneralPilot.histogram_joint n (leafBins T)

end NoLog
