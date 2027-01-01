import PrunedTree.Rule

/-! # The rule with a constant price

An interval may be cut if its length is at least n^(-2) and it has at least K log n observations. `flatTree lam K X` is a
tree with the largest sum of the gains minus lam N / (n² |I|). If there are several, it is the first one in a fixed list
of all finite sets of pairs. `flat lam K X` are its leaves as bins. As in `PrunedTree.Rule`, this is a rule, and the
histogram is measurable. -/

open Set MeasureTheory
open scoped Classical
noncomputable section
namespace OracleCount.PrunedTree.Flat
open GeneralPilot hiding bias
variable {n : ℕ} {lam K : ℝ} {T : Finset (ℕ × ℕ)}

/-- The gains minus lam times the constant price, for the masses m. -/
def flatScore (lam : ℝ) (m : ℕ × ℕ → ℝ) (n : ℕ) (T : Finset (ℕ × ℕ)) : ℝ :=
  ∑ i ∈ T, (haar m i ^ 2 - lam * (2^i.1 * m i / n))

/-- A tree that cuts only intervals with at least K log n observations. -/
def FullTree (K : ℝ) (X : Fin n → ℝ) (T : Finset (ℕ × ℕ)) : Prop :=
  IsTree n T ∧ ∀ i ∈ T, K * Real.log n ≤ n * share X i

/-- All these trees. -/
def fullTrees (K : ℝ) (X : Fin n → ℝ) : Finset (Finset (ℕ × ℕ)) := (trees n).filter (FullTree K X)

theorem mem_fullTrees {X : Fin n → ℝ} : T ∈ fullTrees K X ↔ FullTree K X T :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨mem_trees.mpr h.1, h⟩⟩

/-- The trees with the largest score for the sample. -/
def flatBest (lam K : ℝ) (X : Fin n → ℝ) : Finset (Finset (ℕ × ℕ)) :=
  (fullTrees K X).filter fun T => ∀ S ∈ fullTrees K X, flatScore lam (share X) n S ≤ flatScore lam (share X) n T

theorem flatBest_nonempty (lam K : ℝ) (X : Fin n → ℝ) : (flatBest lam K X).Nonempty := by
  obtain ⟨T, h1, h2⟩ := Finset.exists_max_image (fullTrees K X) (flatScore lam (share X) n)
    ⟨∅, mem_fullTrees.mpr (by simp [FullTree, IsTree])⟩
  exact ⟨T, Finset.mem_filter.mpr ⟨h1, h2⟩⟩

/-- **The tree that the rule takes.** -/
def flatTree (lam K : ℝ) (X : Fin n → ℝ) : Finset (ℕ × ℕ) := first (flatBest lam K X)

/-- **The bins of the rule.** -/
def flat (lam K : ℝ) (X : Fin n → ℝ) : Bins := leafBins (flatTree lam K X)

theorem flatTree_mem (lam K : ℝ) (X : Fin n → ℝ) : flatTree lam K X ∈ flatBest lam K X := by
  rw [flatTree, first, dite_eq_left (flatBest_nonempty lam K X)]
  exact (Finset.exists_min_image _ Encodable.encode (flatBest_nonempty lam K X)).choose_spec.1

theorem flatTree_full (lam K : ℝ) (X : Fin n → ℝ) : FullTree K X (flatTree lam K X) :=
  mem_fullTrees.mp (Finset.mem_filter.mp (flatTree_mem lam K X)).1

theorem flatTree_best (lam K : ℝ) (X : Fin n → ℝ) {S : Finset (ℕ × ℕ)} (hS : FullTree K X S) :
    flatScore lam (share X) n S ≤ flatScore lam (share X) n (flatTree lam K X) :=
  (Finset.mem_filter.mp (flatTree_mem lam K X)).2 S (mem_fullTrees.mpr hS)

theorem measurable_flatScore (lam : ℝ) (T : Finset (ℕ × ℕ)) :
    Measurable fun X : Fin n → ℝ => flatScore lam (share X) n T := by
  unfold flatScore haar
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 := measurable_share (n := n) i
  have h2 := measurable_share (n := n) (low i)
  have h3 := measurable_share (n := n) (high i)
  fun_prop

theorem full_event (K : ℝ) (T : Finset (ℕ × ℕ)) : MeasurableSet {X : Fin n → ℝ | FullTree K X T} := by
  have e : {X : Fin n → ℝ | FullTree K X T} = {_X | IsTree n T} ∩ ⋂ i ∈ T, {X | K * Real.log n ≤ n * share X i} := by
    ext X; simp [FullTree]
  rw [e]
  exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_le measurable_const ((measurable_share i).const_mul _))

theorem flatBest_event (lam K : ℝ) (B : Finset (Finset (ℕ × ℕ))) :
    MeasurableSet {X : Fin n → ℝ | flatBest lam K X = B} := by
  have h1 (T) : MeasurableSet {X : Fin n → ℝ | T ∈ flatBest lam K X} := by
    have e : {X : Fin n → ℝ | T ∈ flatBest lam K X} = {X | FullTree K X T} ∩
        ⋂ S ∈ trees n, ({X | FullTree K X S}ᶜ ∪ {X | flatScore lam (share X) n S ≤ flatScore lam (share X) n T}) := by
      ext X
      simp only [flatBest, Finset.mem_filter, mem_fullTrees, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union,
        mem_compl_iff]
      refine and_congr_right fun _ => ⟨fun h S _ => ?_, fun h S hS => ?_⟩
      · by_cases hS : FullTree K X S
        · exact Or.inr (h S hS)
        · exact Or.inl hS
      · exact (h S (mem_trees.mpr hS.1)).resolve_left (not_not_intro hS)
    rw [e]
    exact (full_event K T).inter (Finset.measurableSet_biInter _ fun S _ => (full_event K S).compl.union
      (measurableSet_le (measurable_flatScore lam S) (measurable_flatScore lam T)))
  have hsub (X : Fin n → ℝ) : flatBest lam K X ⊆ trees n := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  by_cases hB : B ⊆ trees n
  · have e : {X : Fin n → ℝ | flatBest lam K X = B} = ⋂ T ∈ trees n, {X | T ∈ flatBest lam K X ↔ T ∈ B} := by
      ext X
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h T _ => by rw [h], fun h => Finset.ext fun T => ?_⟩
      by_cases hT : T ∈ trees n
      · exact h T hT
      · exact ⟨fun h1 => absurd (hsub X h1) hT, fun h1 => absurd (hB h1) hT⟩
    rw [e]
    exact Finset.measurableSet_biInter _ fun T _ => (h1 T).iff (MeasurableSet.const _)
  · have e : {X : Fin n → ℝ | flatBest lam K X = B} = ∅ :=
      eq_empty_of_forall_notMem fun X hX => hB (by rw [← show flatBest lam K X = B from hX]; exact hsub X)
    rw [e]; exact MeasurableSet.empty

theorem flatTree_event (lam K : ℝ) (T : Finset (ℕ × ℕ)) : MeasurableSet {X : Fin n → ℝ | flatTree lam K X = T} := by
  have e : {X : Fin n → ℝ | flatTree lam K X = T} =
      ⋃ B ∈ (trees n).powerset.filter (fun B => first B = T), {X | flatBest lam K X = B} := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun h => ⟨_, ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _), h⟩, rfl⟩, ?_⟩
    rintro ⟨B, ⟨-, h⟩, rfl⟩; exact h
  rw [e]
  exact Finset.measurableSet_biUnion _ fun B _ => flatBest_event lam K B

/-- **This is a rule**: it takes finitely many values, each on a measurable event. -/
theorem flat_rule (n : ℕ) (lam K : ℝ) : CountableRule (flat (n := n) lam K) := by
  constructor
  · refine ((trees n).finite_toSet.image leafBins).countable.mono ?_
    rintro _ ⟨X, rfl⟩
    exact ⟨_, mem_trees.mpr (flatTree_full lam K X).1, rfl⟩
  · intro b
    have e : {X : Fin n → ℝ | flat lam K X = b} =
        ⋃ T ∈ (trees n).filter (fun T => leafBins T = b), {X | flatTree lam K X = T} := by
      ext X
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_filter]
      refine ⟨fun h => ⟨_, ⟨mem_trees.mpr (flatTree_full lam K X).1, h⟩, rfl⟩, ?_⟩
      rintro ⟨T, ⟨-, h⟩, h1⟩; rw [flat, h1, h]
    rw [e]
    exact Finset.measurableSet_biUnion _ fun T _ => flatTree_event lam K T

theorem flat_partition (lam K : ℝ) (X : Fin n → ℝ) : FreePartition (flat lam K X) := (flatTree_full lam K X).1.partition

/-- **The estimate is measurable** in the sample and the place. -/
theorem flat_measurable (n : ℕ) (lam K : ℝ) :
    Measurable (Function.uncurry fun (X : Fin n → ℝ) x => histogram X (flat lam K X) x) :=
  measurable_choice (c := flatTree (n := n) lam K) (s := trees n)
    (F := fun T z => histogram z.1 (leafBins T) z.2) (fun X => mem_trees.mpr (flatTree_full lam K X).1)
    (flatTree_event lam K) fun T => histogram_joint n (leafBins T)

end OracleCount.PrunedTree.Flat
