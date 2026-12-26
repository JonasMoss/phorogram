module
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! A subdivision principle for adjoining positive and low-density patches. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

theorem edge_cover (P : ℝ → ℝ → Prop) (U V : Set ℝ) (hu : IsOpen U) (hv : IsOpen V)
    (hc : Icc (0:ℝ) 1 ⊆ U ∪ V)
    (base : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (Icc a b ⊆ U ∨ Icc a b ⊆ V) → P a b)
    (join : ∀ a b d, 0 ≤ a → a < b → b < d → d ≤ 1 → P a b → P b d → P a d) : P 0 1 := by
  let c : Bool → Set (Icc (0:ℝ) 1) := fun i => Subtype.val ⁻¹' (if i then V else U)
  have ho : ∀ i, IsOpen (c i) := by
    rintro (_|_)
    · exact hu.preimage continuous_subtypeVal
    · exact hv.preimage continuous_subtypeVal
  have hcov : univ ⊆ ⋃ i, c i := by
    intro t _
    rcases hc t.property with h|h
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩
  obtain ⟨t,ht,hm,⟨m,hend⟩,hstep⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one ho hcov
  have aux (n : ℕ) : (t n : ℝ) = 0 ∨ P 0 (t n) := by
    induction n with
    | zero => exact Or.inl ht
    | succ n ih =>
      have hle : (t n : ℝ) ≤ t (n+1) := hm (Nat.le_succ _)
      rcases hle.eq_or_lt with h|h
      · rw [← h]; exact ih
      obtain ⟨i,hi⟩ := hstep n
      have hi' : Icc (t n : ℝ) (t (n+1)) ⊆ (if i then V else U) := by
        intro x hx
        exact hi (show (⟨x, (t n).property.1.trans hx.1, hx.2.trans (t (n+1)).property.2⟩ :
          Icc (0:ℝ) 1) ∈ Icc (t n) (t (n+1)) from ⟨hx.1,hx.2⟩)
      have hnow := base _ _ (t n).property.1 h (t (n+1)).property.2
        (by cases i; exact .inl hi'; exact .inr hi')
      right
      rcases (t n).property.1.eq_or_lt with hz|hz
      · rwa [← hz] at hnow
      exact join _ _ _ le_rfl hz h (t (n+1)).property.2 (ih.resolve_left hz.ne') hnow
  simpa only [hend m le_rfl, one_ne_zero, false_or] using aux m

end OracleCount.Penalised
