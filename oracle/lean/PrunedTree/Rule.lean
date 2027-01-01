import PrunedTree.Compare

/-! # The pruned tree

`chosen lam X` is a tree with the largest score for the sample X. If there are several, it is the first one in a fixed
list of all finite sets of pairs. `pruned lam X` are its leaves as bins. This is a rule in the sense of the repository:
it gives a partition, takes finitely many values, and each on a measurable event (`pruned_rule`). The histogram is
measurable in the sample and the place (`pruned_measurable`). -/

open Set MeasureTheory
open scoped Classical
noncomputable section
namespace OracleCount.PrunedTree
open GeneralPilot hiding bias
variable {n : ℕ} {lam : ℝ} {T : Finset (ℕ × ℕ)}

/-- The intervals that may be cut, as a finite set. -/
def allowed (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range (n^2+1) ×ˢ Finset.range (n^2+1)).filter (Allowed n)

/-- All trees. -/
def trees (n : ℕ) : Finset (Finset (ℕ × ℕ)) := (allowed n).powerset.filter (IsTree n)

theorem mem_allowed {i : ℕ × ℕ} : i ∈ allowed n ↔ Allowed n i := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have h1 : i.1 < 2^i.1 := Nat.lt_two_pow_self
  have h2 := h.1
  have h3 := h.2
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor <;> omega

theorem mem_trees : T ∈ trees n ↔ IsTree n T := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  exact Finset.mem_powerset.mpr fun i hi => mem_allowed.mpr (h i hi).1

/-- The trees with the largest score for the sample. -/
def bestTrees (lam : ℝ) (X : Fin n → ℝ) : Finset (Finset (ℕ × ℕ)) :=
  (trees n).filter fun T => ∀ S ∈ trees n, score lam (share X) n S ≤ score lam (share X) n T

theorem bestTrees_nonempty (lam : ℝ) (X : Fin n → ℝ) : (bestTrees lam X).Nonempty := by
  obtain ⟨T, h1, h2⟩ := Finset.exists_max_image (trees n) (score lam (share X) n)
    ⟨∅, mem_trees.mpr (by simp [IsTree])⟩
  exact ⟨T, Finset.mem_filter.mpr ⟨h1, h2⟩⟩

/-- The first member of a finite set of trees, in a fixed list of all finite sets of pairs. -/
def first (B : Finset (Finset (ℕ × ℕ))) : Finset (ℕ × ℕ) :=
  if h : B.Nonempty then (Finset.exists_min_image B Encodable.encode h).choose else ∅

/-- **The tree that the rule takes.** -/
def chosen (lam : ℝ) (X : Fin n → ℝ) : Finset (ℕ × ℕ) := first (bestTrees lam X)

/-- **The bins of the rule.** -/
def pruned (lam : ℝ) (X : Fin n → ℝ) : Bins := leafBins (chosen lam X)

theorem chosen_mem (lam : ℝ) (X : Fin n → ℝ) : chosen lam X ∈ bestTrees lam X := by
  rw [chosen, first, dite_eq_left (bestTrees_nonempty lam X)]
  exact (Finset.exists_min_image _ Encodable.encode (bestTrees_nonempty lam X)).choose_spec.1

theorem chosen_tree (lam : ℝ) (X : Fin n → ℝ) : IsTree n (chosen lam X) :=
  mem_trees.mp (Finset.mem_filter.mp (chosen_mem lam X)).1

theorem chosen_best (lam : ℝ) (X : Fin n → ℝ) {S : Finset (ℕ × ℕ)} (hS : IsTree n S) :
    score lam (share X) n S ≤ score lam (share X) n (chosen lam X) :=
  (Finset.mem_filter.mp (chosen_mem lam X)).2 S (mem_trees.mpr hS)

theorem measurable_share (i : ℕ × ℕ) : Measurable fun X : Fin n → ℝ => share X i := measurable_sampleMass n _ _

theorem measurable_score (lam : ℝ) (T : Finset (ℕ × ℕ)) :
    Measurable fun X : Fin n → ℝ => score lam (share X) n T := by
  unfold score haar pay
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 := measurable_share (n := n) i
  have h2 := measurable_share (n := n) (low i)
  have h3 := measurable_share (n := n) (high i)
  fun_prop

theorem bestTrees_event (lam : ℝ) (B : Finset (Finset (ℕ × ℕ))) :
    MeasurableSet {X : Fin n → ℝ | bestTrees lam X = B} := by
  have h1 (T) : MeasurableSet {X : Fin n → ℝ | T ∈ bestTrees lam X} := by
    have e : {X : Fin n → ℝ | T ∈ bestTrees lam X} =
        {_X | T ∈ trees n} ∩ ⋂ S ∈ trees n, {X | score lam (share X) n S ≤ score lam (share X) n T} := by
      ext X; simp [bestTrees]
    rw [e]
    exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun S _ =>
      measurableSet_le (measurable_score lam S) (measurable_score lam T))
  by_cases hB : B ⊆ trees n
  · have e : {X : Fin n → ℝ | bestTrees lam X = B} =
        ⋂ T ∈ trees n, {X | T ∈ bestTrees lam X ↔ T ∈ B} := by
      ext X
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h T _ => by rw [h], fun h => Finset.ext fun T => ?_⟩
      by_cases hT : T ∈ trees n
      · exact h T hT
      · exact ⟨fun h1 => absurd (Finset.mem_filter.mp h1).1 hT, fun h1 => absurd (hB h1) hT⟩
    rw [e]
    exact Finset.measurableSet_biInter _ fun T _ => (h1 T).iff (MeasurableSet.const _)
  · have e : {X : Fin n → ℝ | bestTrees lam X = B} = ∅ :=
      eq_empty_of_forall_notMem fun X hX => hB (by
        rw [← show bestTrees lam X = B from hX]; exact Finset.filter_subset _ _)
    rw [e]; exact MeasurableSet.empty

theorem chosen_event (lam : ℝ) (T : Finset (ℕ × ℕ)) : MeasurableSet {X : Fin n → ℝ | chosen lam X = T} := by
  have e : {X : Fin n → ℝ | chosen lam X = T} =
      ⋃ B ∈ (trees n).powerset.filter (fun B => first B = T), {X | bestTrees lam X = B} := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun h => ⟨_, ⟨Finset.filter_subset _ _, h⟩, rfl⟩, ?_⟩
    rintro ⟨B, ⟨-, h⟩, rfl⟩; exact h
  rw [e]
  exact Finset.measurableSet_biUnion _ fun B _ => bestTrees_event lam B

/-- **The pruned tree is a rule**: it takes finitely many values, each on a measurable event. -/
theorem pruned_rule (n : ℕ) (lam : ℝ) : CountableRule (pruned (n := n) lam) := by
  constructor
  · refine ((trees n).finite_toSet.image leafBins).countable.mono ?_
    rintro _ ⟨X, rfl⟩
    exact ⟨_, mem_trees.mpr (chosen_tree lam X), rfl⟩
  · intro b
    have e : {X : Fin n → ℝ | pruned lam X = b} =
        ⋃ T ∈ (trees n).filter (fun T => leafBins T = b), {X | chosen lam X = T} := by
      ext X
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_filter]
      refine ⟨fun h => ⟨_, ⟨mem_trees.mpr (chosen_tree lam X), h⟩, rfl⟩, ?_⟩
      rintro ⟨T, ⟨-, h⟩, h1⟩; rw [pruned, h1, h]
    rw [e]
    exact Finset.measurableSet_biUnion _ fun T _ => chosen_event lam T

theorem pruned_partition (lam : ℝ) (X : Fin n → ℝ) : FreePartition (pruned lam X) := (chosen_tree lam X).partition

/-- A function that is chosen among finitely many measurable ones, on measurable events, is measurable. -/
theorem measurable_choice {α β : Type*} [MeasurableSpace α] {c : α → β} {s : Finset β} (hc : ∀ a, c a ∈ s)
    (hm : ∀ b, MeasurableSet {a | c a = b}) {F : β → α × ℝ → ℝ} (hF : ∀ b, Measurable (F b)) :
    Measurable fun z : α × ℝ => F (c z.1) z := by
  have e : (fun z : α × ℝ => F (c z.1) z) = fun z => ∑ b ∈ s, (Prod.fst ⁻¹' {a | c a = b}).indicator (F b) z := by
    funext z
    rw [Finset.sum_eq_single_of_mem (c z.1) (hc z.1) fun b _ hb => indicator_of_notMem (fun h => hb (Eq.symm h)) _,
      indicator_of_mem (by exact rfl)]
  rw [e]
  exact Finset.measurable_fun_sum _ fun b _ => (hF b).indicator (measurable_fst (hm b))

/-- **The estimate is measurable** in the sample and the place. -/
theorem pruned_measurable (n : ℕ) (lam : ℝ) :
    Measurable (Function.uncurry fun (X : Fin n → ℝ) x => histogram X (pruned lam X) x) :=
  measurable_choice (c := chosen (n := n) lam) (s := trees n)
    (F := fun T z => histogram z.1 (leafBins T) z.2) (fun X => mem_trees.mpr (chosen_tree lam X)) (chosen_event lam)
    fun T => histogram_joint n (leafBins T)

end OracleCount.PrunedTree
