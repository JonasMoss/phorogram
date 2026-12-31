import Greedy.RateLower

/-!
# Greedy splitting from several starts, and the best histogram on the pooled cuts

For each number j in a list, split [0,1] into j equal bins and go on with a greedy rule as in
Greedy/RateTree.lean, on the same sample. Pool the cuts of all these trees. The loss of a pool is the
least loss of a histogram on [0,1] with all its cuts in the pool. The boundaries of the starting bins
are not in the pool, unless they are added.
-/

open MeasureTheory Set
noncomputable section
namespace GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ}

/-- The end i/j of a bin of the start with j equal bins. An observation at an inner end goes to the
right, and an observation at 1 is in the last bin. -/
def mark (X : List ℝ) (j i : ℕ) : Cut X := if i = j then right X else cutAt X ((i:ℝ)/j)

/-- All cuts that a rule makes in the j equal bins, in any generation. The ends of the j bins are
not among them. -/
def treeCuts (pick : Rule X) (j : ℕ) : Set (Cut X) :=
  {c | ∃ i < j, ∃ d, c ∈ cuts pick d (mark X j i) (mark X j (i+1))}

/-- The pooled cuts of the trees from all starts in the list js. Each start has its own rule. -/
def pool (pick : ℕ → Rule X) (js : List ℕ) : Set (Cut X) := {c | ∃ j ∈ js, c ∈ treeCuts (pick j) j}

/-- The inner boundaries of the starting bins. -/
def starts (X : List ℝ) (js : List ℕ) : Set (Cut X) :=
  {c | ∃ j ∈ js, ∃ i, 0 < i ∧ i < j ∧ c = mark X j i}

/-- The least loss of a histogram on [0,1] whose inner cuts all lie in S. -/
def poolLoss (f : ℝ → ℝ) (S : Set (Cut X)) : ℝ :=
  ⨅ cs : {cs : List (Cut X) // Cuts (left X) cs (right X) ∧ ∀ c ∈ cs, c ∈ S},
    loss f (left X) cs.1 (right X)

theorem mark_x {j i : ℕ} (hj : 0 < j) : (mark X j i).x = (i:ℝ)/j := by
  have : (j:ℝ) ≠ 0 := by positivity
  unfold mark; split
  · next h => subst h; simp [right, this]
  · rfl

theorem mark_mem {j i : ℕ} (hi : i < j) : 0 ≤ (mark X j i).x ∧
    (mark X j i).x < (mark X j (i+1)).x ∧ (mark X j (i+1)).x ≤ 1 := by
  have hj : 0 < j := by omega
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  rw [mark_x hj, mark_x hj]
  refine ⟨by positivity, by push_cast; gcongr; linarith, (div_le_one hj').mpr (by exact_mod_cast hi)⟩

/-- The start with one bin is the bin [0,1] of Greedy/RateTree.lean. -/
theorem mark_one : mark X 1 0 = left X ∧ mark X 1 1 = right X := by simp [mark, left]

theorem poolLoss_bdd (f : ℝ → ℝ) (S : Set (Cut X)) : BddBelow (range
    fun cs : {cs : List (Cut X) // Cuts (left X) cs (right X) ∧ ∀ c ∈ cs, c ∈ S} =>
      loss f (left X) cs.1 (right X)) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact loss_nonneg zero_le_one⟩

theorem poolLoss_le {S : Set (Cut X)} {cs : List (Cut X)} (h : Cuts (left X) cs (right X))
    (hS : ∀ c ∈ cs, c ∈ S) : poolLoss f S ≤ loss f (left X) cs (right X) :=
  ciInf_le (poolLoss_bdd f S) ⟨cs, h, hS⟩

theorem nil_cuts : Cuts (left X) [] (right X) := increasing_nil.mpr zero_lt_one

theorem le_poolLoss {S : Set (Cut X)} {v : ℝ}
    (h : ∀ cs, Cuts (left X) cs (right X) → (∀ c ∈ cs, c ∈ S) → v ≤ loss f (left X) cs (right X)) :
    v ≤ poolLoss f S :=
  have : Nonempty {cs : List (Cut X) // Cuts (left X) cs (right X) ∧ ∀ c ∈ cs, c ∈ S} :=
    ⟨[], nil_cuts, by simp⟩
  le_ciInf fun cs => h cs.1 cs.2.1 cs.2.2

theorem poolLoss_nonneg (f : ℝ → ℝ) (S : Set (Cut X)) : 0 ≤ poolLoss f S :=
  le_poolLoss fun _ _ _ => loss_nonneg zero_le_one

/-- More cuts to choose from never raise the least loss. -/
theorem poolLoss_anti {S T : Set (Cut X)} (h : S ⊆ T) : poolLoss f T ≤ poolLoss f S :=
  le_poolLoss fun _ h1 h2 => poolLoss_le h1 fun c hc => h (h2 c hc)

theorem poolLoss_le_one (f : ℝ → ℝ) (S : Set (Cut X)) : poolLoss f S ≤ loss f (left X) [] (right X) :=
  poolLoss_le nil_cuts (by simp)

/-- Greedy cuts lie strictly inside [0,1]. -/
theorem pool_mem {pick : ℕ → Rule X} {js : List ℕ} (h : ∀ j ∈ js, Greedy f (pick j)) {c : Cut X}
    (hc : c ∈ pool pick js) : 0 < c.x ∧ c.x < 1 := by
  obtain ⟨j, hj, i, hi, d, hd⟩ := hc
  obtain ⟨h1, h2, h3⟩ := mark_mem (X := X) hi
  have h4 := ((h j hj).cuts_ok d h1 h2 h3).mem c hd
  exact ⟨h1.trans_lt h4.1, h4.2.trans_le h3⟩

/-- The pool of the start with one bin contains the tree of Greedy/RateTree.lean, so its loss is at
most the loss of that tree. -/
theorem poolLoss_le_tree {pick : ℕ → Rule X} {js : List ℕ} (h1 : 1 ∈ js) (h : Greedy f (pick 1)) :
    poolLoss f (pool pick js) ≤ treeLoss f (pick 1) :=
  le_ciInf fun d => poolLoss_le (h.cuts_ok d le_rfl zero_lt_one le_rfl) fun c hc =>
    ⟨1, h1, 0, one_pos, d, by rwa [mark_one.1, mark_one.2]⟩

/-- For almost every sample no pool has less than the least loss over all partitions. -/
theorem oracle_le_pool {n : ℕ} (h : OracleCount.H1Density f) (hn : 0 < n) :
    ∀ᵐ X ∂OracleCount.GeneralPilot.sampleLaw f n, ∀ S : Set (Cut (List.ofFn X)),
      OracleCount.GeneralPilot.oracleLoss f X ≤ poolLoss f S := by
  filter_upwards [oracle_le h hn] with X hX S
  exact le_poolLoss fun cs h1 _ => hX cs h1

end GreedyStuck
