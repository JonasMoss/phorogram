module

public import TameBins.ProfileLlnBest
public import TameBins.ProfileAssemblyWindow
import Mathlib.Tactic

/-!
# The law of large numbers: bins and places

`tallyAt` is additive in the set of places, and it is at most the number of points there.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks Frame num)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {M z r₀ Y : ℝ} {r₁ : EReal} {X : Fin n → ℝ} {P : Bins}
  {J J' : Set ℝ} {cs : List ℕ} {k : ℕ}

theorem marks_finite (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (X : Fin n → ℝ) : (marks f r₀ r₁ X).Finite :=
  ((finite_range X).subset inter_subset_left).image _

/-- The last observation of `e` has its place in `J`. -/
def Last (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (J : Set ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : Prop :=
  ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧ place f n r₀ (X i) ∈ J ∧
    ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i

/-- The bins that `tallyAt` counts. -/
def Counted (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (J : Set ℝ) (X : Fin n → ℝ) (P : Bins) (k : ℕ) :
    Set (ℝ × ℝ) := {e ∈ (P : Set (ℝ × ℝ)) | (k = 0 ∨ n * sampleMass X e.1 e.2 = k) ∧
      Last f r₀ r₁ J X e}

theorem tally_eq (J : Set ℝ) (k : ℕ) :
    tallyAt f r₀ r₁ J X P k = (Counted f r₀ r₁ J X P k).ncard := by
  unfold tallyAt Counted
  split_ifs with h
  · rw [allAt]; congr 1; ext e; simp [h, Last]
  · rw [lastAt]; congr 1; ext e; simp [h, Last]

theorem counted_finite : (Counted f r₀ r₁ J X P k).Finite := P.finite_toSet.subset fun _ h => h.1

theorem tally_union (h : Disjoint J J') : tallyAt f r₀ r₁ (J ∪ J') X P k =
    tallyAt f r₀ r₁ J X P k + tallyAt f r₀ r₁ J' X P k := by
  rw [tally_eq, tally_eq, tally_eq, ← ncard_union_eq _ counted_finite counted_finite]
  · congr 1; ext e
    constructor
    · rintro ⟨h1, h2, i, h3, h4, h5 | h5, h6⟩
      · exact .inl ⟨h1, h2, i, h3, h4, h5, h6⟩
      · exact .inr ⟨h1, h2, i, h3, h4, h5, h6⟩
    · rintro (⟨h1, h2, i, h3, h4, h5, h6⟩ | ⟨h1, h2, i, h3, h4, h5, h6⟩)
      · exact ⟨h1, h2, i, h3, h4, .inl h5, h6⟩
      · exact ⟨h1, h2, i, h3, h4, .inr h5, h6⟩
  · rw [disjoint_left]
    rintro e ⟨-, -, i, h3, -, h5, h6⟩ ⟨-, -, j, g3, -, g5, g6⟩
    have : X i = X j := le_antisymm (g6 i h3) (h6 j g3)
    exact disjoint_left.1 h h5 (this ▸ g5)

theorem tally_sum {ι : Type*} (A : Finset ι) (I : ι → Set ℝ)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (I i) (I j)) :
    tallyAt f r₀ r₁ (⋃ i ∈ A, I i) X P k = ∑ i ∈ A, tallyAt f r₀ r₁ (I i) X P k := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [tally_eq]
    simp [Counted, Last]
  | insert a A ha ih =>
    rw [Finset.set_biUnion_insert, tally_union, Finset.sum_insert ha, ih fun i hi j hj =>
      h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)]
    rw [disjoint_iUnion₂_right]
    exact fun j hj => h a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
      fun e => ha (e ▸ hj)

/-- There is at most one bin for each point. -/
theorem tally_le (hF : Frame f D n M z r₀ r₁ Y) (hM : 0 < M) (hP : OracleCount.LineFit X P) :
    tallyAt f r₀ r₁ J X P k ≤ num (marks f r₀ r₁ X) J := by
  classical
  rw [tally_eq, num]
  have hV := Sparse.Det.chart hF hM
  let g (e : ℝ × ℝ) : ℝ := if h : Last f r₀ r₁ J X e then place f n r₀ (X h.choose) else 0
  have hg : ∀ e ∈ Counted f r₀ r₁ J X P k, ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧
      place f n r₀ (X i) ∈ J ∧ g e = place f n r₀ (X i) := fun e he => by
    have h := he.2.2
    refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1, ?_⟩
    simp only [g, h, dite_true]
  refine ncard_le_ncard_of_injOn g (fun e he => ?_) (fun e he e' he' hee => ?_)
    ((marks_finite f r₀ r₁ X).inter_of_left _)
  · obtain ⟨i, h1, h2, h3, h4⟩ := hg e he
    rw [h4]
    exact ⟨⟨_, ⟨⟨i, rfl⟩, h2⟩, rfl⟩, h3⟩
  · obtain ⟨i, h1, h2, h3, h4⟩ := hg e he
    obtain ⟨j, g1, g2, g3, g4⟩ := hg e' he'
    have h5 := (Sparse.Prob.place_mem hF _).2 h2
    have h6 : X i = X j := hV.inj h5.1 h5.2 (by rw [← h4, ← g4, hee])
    rw [← h6] at g1
    rcases hP.sep e he.1 e' he'.1 with h7 | h7 | h7
    · exact h7
    · exact absurd h1.2 (not_lt.2 (h7.trans g1.1))
    · exact absurd g1.2 (not_lt.2 (h7.trans h1.1))

/-- The counts of a list give all values of `tallyAt`. -/
theorem tally_list (hn : 0 < n) (h1 : ∀ c ∈ cs, 1 ≤ c) (h2 : cs.sum ≤ n)
    (h : ∀ k, lastAt f r₀ r₁ J X P k = cs.count k) (k : ℕ) :
    tallyAt f r₀ r₁ J X P k = size k cs := by
  unfold tallyAt
  split_ifs with hk
  · subst hk
    rw [Assembly.allAt_eq hn]
    obtain ⟨h3, h4⟩ := size_sum h1 n
    have e : ∑ k ∈ Finset.range n, lastAt f r₀ r₁ J X P (k + 1) =
        ∑ k ∈ Finset.range n, size (k + 1) cs :=
      Finset.sum_congr rfl fun k _ => by rw [h, size, ite_eq_right (Nat.succ_ne_zero k)]
    rw [e]
    set a := ∑ k ∈ Finset.range n, size (k + 1) cs
    have h5 : size 0 cs - a = 0 := by
      by_contra h6
      have := Nat.mul_le_mul_left (n + 1) (Nat.one_le_iff_ne_zero.2 h6)
      omega
    omega
  · rw [h, size, ite_eq_right hk]

end TameBins.Profile.Lln
