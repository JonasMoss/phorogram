module
public import Patterns.WindowProfile
import Mathlib.Tactic

/-! # The missing midpoint split is visible

See oracle/notes/split-patterns.md, sections 6 and 7.1. For the one
partition that fails at the root, use the first two quarters of a
double-length interval. This gives a strict menu inclusion to which
the equality direction of Theorem 10 applies.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Grouping
open Set

/-- A unit charge for a leaf straddling the test point. -/
private def straddles (x : ℝ) : Cost := fun l r => if l < x ∧ x < r then 1 else 0

private theorem fold_zero {ι : Type} {S : ι → Pattern} (t : PTree S) (l r : ℝ) :
    t.fold (fun _ _ => 0) l r = 0 := by
  induction t generalizing l r with
  | leaf => rfl
  | node i c ih => simp only [PTree.fold,ih,Finset.sum_const_zero]

private theorem mark_iff {ι : Type} {S : ι → Pattern} (t : PTree S) {l r x : ℝ}
    (hlr : l < r) (hx : x ∈ Icc l r) :
    x ∈ t.marks l r ↔ t.fold (straddles x) l r ≤ 0 := by
  constructor
  · intro h
    refine (t.charge_le (fun _ => 0) _ ?_).trans (by simp)
    intro e he
    have hn : ¬ (e.1 < x ∧ x < e.2) := by
      rcases t.gap hlr he h with hh|hh
      · exact fun h => h.1.not_ge hh
      · exact fun h => h.2.not_ge hh
    simp [straddles,hn]
  · intro h
    by_contra hn
    have hr : x < r := lt_of_le_of_ne hx.2 (fun e => hn (Or.inr (Or.inl e)))
    obtain ⟨e,he,hl,hu⟩ := t.cover (show x ∈ Ico l r from ⟨hx.1,hr⟩)
    have hlt : e.1 < x := lt_of_le_of_ne hl
      (fun a => hn (Or.inr (Or.inr ⟨e,he,Or.inl a.symm⟩)))
    have hi := t.fold_raise (f := fun _ _ => 0) (g := straddles x)
      (fun a _ => by unfold straddles; split <;> norm_num) he
    rw [fold_zero,sub_zero,sub_zero,show straddles x e.1 e.2 = 1 from ite_eq_left ⟨hlt,hu⟩] at hi
    exact one_pos.not_ge (hi.trans h)

/-- The exceptional two-cell partition is the left half of four quarters. -/
theorem exact_window (t : PTree enlarged) :
    ∃ r ≥ (1:ℝ), ∃ u : PTree old, clipMarks (u.marks 0 r) = t.marks 0 1 := by
  have repr : ∃ r ≥ (1:ℝ), ∃ u : PTree old, ∀ x ∈ Icc (0:ℝ) 1,
      u.fold (straddles x) 0 r = t.fold (straddles x) 0 1 := by
    rcases repack t with ⟨u,hu⟩|ht
    · exact ⟨1,le_rfl,u,fun x _ => by rw [hu]⟩
    · refine ⟨2,by norm_num,four,?_⟩
      intro x hx
      rw [four_fold,ht]
      unfold split
      norm_num [straddles,not_lt_of_ge hx.2,show ¬(3:ℝ)/2 < x by linarith [hx.2]]
  obtain ⟨r,hr,u,hu⟩ := repr
  refine ⟨r,hr,u,?_⟩
  ext x
  have eq (hx : x ∈ Icc (0:ℝ) 1) : x ∈ u.marks 0 r ↔ x ∈ t.marks 0 1 := by
    rw [mark_iff u (zero_lt_one.trans_le hr) ⟨hx.1,hx.2.trans hr⟩,
      mark_iff t zero_lt_one hx, hu x hx]
  constructor
  · rintro (h|h|⟨hx,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (eq hx).mp h
  · intro h
    exact Or.inr (Or.inr ⟨t.marks_in h,(eq (t.marks_in h)).mpr h⟩)

theorem sees_enlarged : Sees old enlarged := by
  intro t δ hd
  obtain ⟨r,hr,u,hu⟩ := exact_window t
  refine ⟨0,r,u,le_rfl,hr,?_⟩
  rw [hu]
  exact ⟨fun x hx => ⟨x,hx,by simpa⟩,fun x hx => ⟨x,hx,by simpa⟩⟩

theorem strict_inclusion : range old ⊂ range enlarged := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact ⟨includeOld i,rfl⟩
  · intro sub
    obtain ⟨i,hi⟩ := sub (mem_range_self (f := enlarged) ⟨half,by decide⟩)
    have h : (old i).k = 2 := congrArg Pattern.k hi
    exact (show 3 ≤ (old i).k from i.property.1).not_gt (by omega)

theorem shared_profile : ∃ P, Profile old P ∧ Profile enlarged P :=
  Window.common_profile strict_inclusion.1 sees_enlarged

#print axioms sees_enlarged
#print axioms shared_profile

end OracleCount.Patterns.Grouping
