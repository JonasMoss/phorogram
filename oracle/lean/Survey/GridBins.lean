import Survey.OneRule
import GridH1.FullCount
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # The number of bins on a grid

Theorem 7.3 of oracle/survey.md. The edges are multiples of 1/M, and a best partition is one with the least loss among
these. There are finitely many, so it exists.

* `grid_order`: the mean of the least number of occupied bins, for all M at once. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {n M : ℕ} {f : ℝ → ℝ}

/-- The multiples of 1/M in [0,1]. -/
def multiples (M : ℕ) : Set ℝ := {x | ∃ j : ℕ, j ≤ M ∧ x = (j:ℝ)/M}

/-- B is a best partition among those with edges at multiples of 1/M. -/
def BestOnGrid (f : ℝ → ℝ) (M : ℕ) (X : Sample n) (B : Bins) : Prop :=
  B ∈ edgesIn (multiples M) ∧ ∀ D ∈ edgesIn (multiples M), loss f (hist X B) ≤ loss f (hist X D)

/-- The least number of occupied bins of a best partition on the grid. -/
def fewestOnGrid (f : ℝ → ℝ) (M : ℕ) (X : Sample n) : ℕ := sInf (occupied X '' {B | BestOnGrid f M X B})

theorem bestOnGrid_iff {X : Sample n} {B : Bins} :
    BestOnGrid f M X B ↔ OracleCount.SharpRisk.GridFit f X M B := by
  simp only [BestOnGrid, OracleCount.SharpRisk.GridFit, loss_hist, partitionOn_iff]
  rfl

/-- There is a best partition on the grid. -/
theorem exists_bestOnGrid (f : ℝ → ℝ) (X : Sample n) (hM : 0 < M) : ∃ B, BestOnGrid f M X B :=
  (OracleCount.GridH1.gridFit_exists f X hM).imp fun _ h => bestOnGrid_iff.mpr h

/-- At most n bins are occupied. -/
theorem occupied_le (X : Sample n) {B : Bins} (hB : IsPartition B) : occupied X B ≤ n := by
  have h := Finset.card_le_card_of_forall_subsingleton (fun e i => X i ∈ Ico e.1 e.2) (s := B.filter fun e => 0 < count X e)
    (t := (Finset.univ : Finset (Fin n))) (fun e he => by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Finset.mem_filter.mp he).2
      exact ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) fun i _ e he d hd => by
      have he1 := (Finset.mem_filter.mp he.1).1
      have h1 := hB.proper e he1
      exact (hB.cover (X i) ⟨h1.1.trans he.2.1, he.2.2.trans_le h1.2.2⟩).unique ⟨he1, he.2⟩
        ⟨(Finset.mem_filter.mp hd.1).1, hd.2⟩
  simpa [occupied] using h

theorem fewestOnGrid_eq (f : ℝ → ℝ) (X : Sample n) (hM : 0 < M) :
    (fewestOnGrid f M X : ℝ) = OracleCount.GridGeneral.gridMinOf f M X := by
  classical
  have hne : (occupied X '' {B | BestOnGrid f M X B}).Nonempty := (exists_bestOnGrid f X hM).elim fun B h => ⟨_, B, h, rfl⟩
  obtain ⟨B, hB, h⟩ := Nat.sInf_mem hne
  have hB' : B ∈ OracleCount.gridPartitions M := OracleCount.mem_gridPartitions.mpr (bestOnGrid_iff.mp hB).1
  have : Nonempty (OracleCount.gridPartitions M) := ⟨⟨B, hB'⟩⟩
  refine le_antisymm (le_ciInf fun D => ?_) ?_
  · split_ifs with hD
    · rw [← occupied_eq, Nat.cast_le]
      exact Nat.sInf_le ⟨D, bestOnGrid_iff.mpr hD, rfl⟩
    · rw [Nat.cast_le, fewestOnGrid, ← h]
      exact occupied_le X hB.1.1
  · refine (ciInf_le (Set.finite_range _).bddBelow (⟨B, hB'⟩ : OracleCount.gridPartitions M)).trans ?_
    rw [ite_eq_left (bestOnGrid_iff.mp hB), ← occupied_eq, h]
    rfl

/-- **Grids.** Let f be a positive density in H¹[0,1] that is not uniform, and m_M the least number of occupied bins of a
best partition with edges at multiples of 1/M. There are c, C > 0 such that for all large n and all M ≥ 1 at once the
mean of m_M is between c and C times min(M, n^(4/15) M^(1/5), n^(2/3)). -/
theorem grid_order (hf : Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hu : NotUniform f) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 1 ≤ M →
      c * min (M:ℝ) (min ((n:ℝ)^(4/15:ℝ) * (M:ℝ)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ))) ≤
        ∫ X, (fewestOnGrid f M X : ℝ) ∂samples f n ∧
      ∫ X, (fewestOnGrid f M X : ℝ) ∂samples f n ≤
        C * min (M:ℝ) (min ((n:ℝ)^(4/15:ℝ) * (M:ℝ)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ))) := by
  obtain ⟨c, C, hc, hC, h⟩ := OracleCount.GridH1.grid_count_full hf.h1 h0 hu
  refine ⟨c, C, hc, hC, h.mono fun n h M hM => ?_⟩
  simp only [samples_eq, fewestOnGrid_eq f _ hM]
  exact h M hM

end Survey
