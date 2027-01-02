module
public import Patterns.Basic
public import Mathlib.Tactic

/-! # Finite menus and countability of their trees

For the Brownian infimum in oracle/notes/split-patterns.md, sections 2
and 7.1, count the trees by depth. The same levels bound the wide
trees in Patterns.Prune. -/
open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Patterns

variable {ι : Type*} {S : ι → Pattern}

/-- All pieces of all patterns have length at least η. -/
structure Fine (S : ι → Pattern) (η : ℝ) : Prop where
  pos : 0 < η
  le : ∀ i j, η ≤ (S i).p j

theorem exists_fine [Finite ι] [Nonempty ι] (S : ι → Pattern) : ∃ η, η ≤ 1 ∧ Fine S η := by
  have : Nonempty (Σ i, Fin (S i).k) := ⟨⟨Classical.arbitrary ι,⟨0,(S _).kpos⟩⟩⟩
  obtain ⟨⟨i,j⟩,h⟩ := Finite.exists_min (fun x : Σ i, Fin (S i).k => (S x.1).p x.2)
  exact ⟨(S i).p j,((S i).p_lt j).le,(S i).pos j,fun i' j' => h ⟨i',j'⟩⟩

def level (S : ι → Pattern) : ℕ → Set (PTree S)
  | 0 => {.leaf}
  | n+1 => insert .leaf (⋃ i, PTree.node i '' Set.univ.pi fun _ => level S n)

theorem level_finite [Finite ι] (n : ℕ) : (level S n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih =>
    exact (finite_iUnion fun i => (Set.Finite.pi fun _ => ih).image _).insert _

instance [Finite ι] : Countable (PTree S) := by
  have all (t : PTree S) : ∀ᶠ n in atTop, t ∈ level S n := by
    induction t with
    | leaf =>
      apply Eventually.of_forall
      rintro (_|n)
      · exact mem_singleton _
      · exact mem_insert _ _
    | node i c ih =>
      apply eventually_atTop.2
      obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_all.2 ih)
      refine ⟨N+1, ?_⟩
      rintro (_|n) h
      · omega
      · rw [level]
        exact Or.inr (mem_iUnion.2 ⟨i,c,fun j _ => hN n (by omega) j,rfl⟩)
  exact countable_univ_iff.mp ((countable_iUnion (fun n => (level_finite (S := S) n).countable)).mono fun t _ =>
    mem_iUnion.2 (all t).exists)

end OracleCount.Patterns
