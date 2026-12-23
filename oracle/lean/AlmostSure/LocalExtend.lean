module

public import AlmostSure.Regular
import Mathlib.Tactic

/-! # Extension of a state to a partition of [0,1]

A state on a block [a,b) is extended to a partition that keeps all its bins. The other bins are at
least v long. They are the rests of the two free cells, and short bins next to the block or
outside it. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {a b v l r : ℝ} {w : Batch}

theorem extend_left (hv : 0 < v) (ha : 2*v ≤ a) (hl : a ≤ l) : ∃ P, PartOn 0 l P ∧
    ∀ e ∈ P, v ≤ e.2-e.1 ∧ (e = (a+v,l) ∨ e.2-e.1 ≤ 3*v ∧ e.1 ≤ a) := by
  classical
  obtain ⟨P, hP, hP', -⟩ := exists_regular (a := 0) (b := a-v) hv (by linarith)
  have hP2 (e) (he : e ∈ P) : v ≤ e.2-e.1 ∧ (e = (a+v,l) ∨ e.2-e.1 ≤ 3*v ∧ e.1 ≤ a) := by
    have h1 := hP' e he
    have h2 := hP.proper e he
    exact ⟨h1.1, .inr ⟨by linarith, by linarith⟩⟩
  by_cases h : l ≤ a+2*v
  · refine ⟨P ∪ {(a-v,l)}, hP.union (.single (by linarith)) (by linarith) (by linarith),
      fun e he => ?_⟩
    rcases Finset.mem_union.mp he with he | he
    · exact hP2 e he
    · rw [Finset.mem_singleton] at he
      subst he
      exact ⟨by simp only; linarith, .inr ⟨by simp only; linarith, by simp only; linarith⟩⟩
  · push Not at h
    refine ⟨P ∪ ({(a-v,a+v)} ∪ {(a+v,l)}), hP.union ((PartOn.single (by linarith)).union
      (.single (by linarith)) (by linarith) (by linarith)) (by linarith) (by linarith),
      fun e he => ?_⟩
    rcases Finset.mem_union.mp he with he | he
    · exact hP2 e he
    rcases Finset.mem_union.mp he with he | he <;> rw [Finset.mem_singleton] at he <;> subst he
    · exact ⟨by simp only; linarith, .inr ⟨by simp only; linarith, by simp only; linarith⟩⟩
    · exact ⟨by simp only; linarith, .inl rfl⟩

theorem extend_right (hv : 0 < v) (hb : b+2*v ≤ 1) (hr : r ≤ b) : ∃ P, PartOn r 1 P ∧
    ∀ e ∈ P, v ≤ e.2-e.1 ∧ (e = (r,b-v) ∨ e.2-e.1 ≤ 3*v ∧ b ≤ e.2) := by
  classical
  obtain ⟨P, hP, hP', -⟩ := exists_regular (a := b+v) (b := 1) hv (by linarith)
  have hP2 (e) (he : e ∈ P) : v ≤ e.2-e.1 ∧ (e = (r,b-v) ∨ e.2-e.1 ≤ 3*v ∧ b ≤ e.2) := by
    have h1 := hP' e he
    have h2 := hP.proper e he
    exact ⟨h1.1, .inr ⟨by linarith, by linarith⟩⟩
  by_cases h : b-2*v ≤ r
  · refine ⟨{(r,b+v)} ∪ P, (PartOn.single (by linarith)).union hP (by linarith) (by linarith),
      fun e he => ?_⟩
    rcases Finset.mem_union.mp he with he | he
    · rw [Finset.mem_singleton] at he
      subst he
      exact ⟨by simp only; linarith, .inr ⟨by simp only; linarith, by simp only; linarith⟩⟩
    · exact hP2 e he
  · push Not at h
    refine ⟨({(r,b-v)} ∪ {(b-v,b+v)}) ∪ P, ((PartOn.single (by linarith)).union
      (.single (by linarith)) (by linarith) (by linarith)).union hP (by linarith) (by linarith),
      fun e he => ?_⟩
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he <;> rw [Finset.mem_singleton] at he <;> subst he
      · exact ⟨by simp only; linarith, .inl rfl⟩
      · exact ⟨by simp only; linarith, .inr ⟨by simp only; linarith, by simp only; linarith⟩⟩
    · exact hP2 e he

/-- **Extension.** All bins of the state are kept. The other bins are the rests of the free cells,
or they are short and not in the interior of the block. -/
theorem IsState.extend {L R : Prop} {s : Cells} (hs : IsState w a b L R s) (hv : 0 < v)
    (ha : 2*v ≤ a) (hb : b+2*v ≤ 1) : ∃ B, FreePartition B ∧ s.bins ⊆ B ∧
    ∀ e ∈ B, e ∈ s.bins ∨ v ≤ e.2-e.1 ∧
      (e = (a+v,s.left) ∨ e = (s.right,b-v) ∨ e.2-e.1 ≤ 3*v ∧ (e.1 ≤ a ∨ b ≤ e.2)) := by
  classical
  obtain ⟨P, hP, hP'⟩ := extend_left (l := s.left) hv ha hs.le_left
  obtain ⟨Q, hQ, hQ'⟩ := extend_right (r := s.right) hv hb hs.le_right
  have h1 := hs.le_left
  have h2 := hs.le_mid
  have h3 := hs.le_right
  refine ⟨P ∪ s.bins ∪ Q, PartOn.free.mp ((hP.union hs.part (by linarith) h2).union hQ
    (by linarith) (by linarith)), fun e he => Finset.mem_union_left _ (Finset.mem_union_right _ he),
    fun e he => ?_⟩
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · obtain ⟨h4, h5⟩ := hP' e he
      exact .inr ⟨h4, h5.imp id fun h => .inr ⟨h.1, .inl h.2⟩⟩
    · exact .inl he
  · obtain ⟨h4, h5⟩ := hQ' e he
    exact .inr ⟨h4, .inr (h5.imp id fun h => ⟨h.1, .inr h.2⟩)⟩

end OracleCount.AlmostSure
