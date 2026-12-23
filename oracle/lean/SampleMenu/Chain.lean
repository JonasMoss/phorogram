module

public import GridGeneral.PlacedSum

/-! # The best chain as a finite set of steps

`exists_chain`: the best chain for a cost c is a finite set of disjoint steps, and the same steps
bound the optimum of every other cost. `opt_ends`: two costs that differ by a factor and an error at
each end of a step have optima that differ by the factor and twice the sum of the errors. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral

/-- The steps of a chain in {0,…,m}: disjoint intervals. -/
structure Steps (C : Finset (ℕ × ℕ)) (m : ℕ) : Prop where
  lt : ∀ p ∈ C, p.1 < p.2 ∧ p.2 ≤ m
  sep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1

theorem exists_chain (c : ℕ → ℕ → ℝ) (m : ℕ) : ∃ C, Steps C m ∧
    opt c m = ∑ p ∈ C, c p.1 p.2 ∧ ∀ c' : ℕ → ℕ → ℝ, opt c' m ≤ ∑ p ∈ C, c' p.1 p.2 := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp [opt_zero], fun c' => by simp [opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq c hm
      obtain ⟨C, hC, h1, h2⟩ := ih i hi
      have hn : (i, m) ∉ C := fun h => by have := (hC.lt _ h).2; simp only at this; omega
      refine ⟨insert (i, m) C, ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩, ?_, fun c' => ?_⟩
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · exact ⟨hi, le_rfl⟩
        · exact ⟨(hC.lt p hp).1, (hC.lt p hp).2.trans hi.le⟩
      · rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
        · exact absurd rfl hne
        · exact Or.inr (hC.lt q hq).2
        · exact Or.inl (hC.lt p hp).2
        · exact hC.sep p hp q hq hne
      · rw [Finset.sum_insert hn, he, h1, add_comm]
      · rw [Finset.sum_insert hn, add_comm]
        exact (opt_le c' hi).trans (by linarith [h2 c'])

/-- Errors at the end points of the steps. -/
theorem opt_ends {c c' : ℕ → ℕ → ℝ} {A : ℝ} {e : ℕ → ℝ} {m : ℕ} (he : ∀ i, 0 ≤ e i)
    (h : ∀ i j, i < j → j ≤ m → c' i j ≤ A * c i j + e i + e j) :
    opt c' m ≤ A * opt c m + 2 * ∑ i ∈ Finset.range (m+1), e i := by
  suffices H : ∀ j ≤ m, opt c' j ≤ A * opt c j + 2 * (∑ i ∈ Finset.range j, e i) + e j by
    have := H m le_rfl
    rw [Finset.sum_range_succ]; linarith [he m]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [opt_zero, Finset.range_zero, Finset.sum_empty]; linarith [he 0]
    · obtain ⟨i, hi, h1⟩ := opt_eq c hj0
      have h2 := ih i hi (hi.le.trans hj)
      have h3 := h i j hi hj
      have h4 : ∑ l ∈ Finset.range (i+1), e l ≤ ∑ l ∈ Finset.range j, e l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi) fun _ _ _ => he _
      rw [Finset.sum_range_succ] at h4
      rw [h1, mul_add]
      linarith [opt_le c' hi]

/-- Two windows that follow each other. -/
theorem opt_parts (c : ℕ → ℕ → ℝ) {k : ℕ → ℕ} (h0 : k 0 = 0) (N : ℕ)
    (hk : ∀ J < N, k J ≤ k (J+1)) : opt c (k N) ≤
      ∑ J ∈ Finset.range N, opt (fun i j => c (k J + i) (k J + j)) (k (J+1) - k J) := by
  induction N with
  | zero => simp [h0, opt_zero]
  | succ N ih =>
    have h1 := opt_add c (k N) (k (N+1) - k N)
    rw [Nat.add_sub_cancel' (hk N (Nat.lt_succ_self N))] at h1
    rw [Finset.sum_range_succ]
    linarith [ih fun J hJ => hk J (hJ.trans (Nat.lt_succ_self N))]

end OracleCount.SampleMenu
