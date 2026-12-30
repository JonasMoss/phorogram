module
public import Patterns.Template
public import Patterns.WindowStrict
import Mathlib.Tactic

/-! # Realizing ordered templates by intervals

See oracle/notes/split-patterns.md, §8. A template represents a pattern
when its leaf intervals on the unit root are the cells of the pattern.
Substitution then preserves every bin on every root.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Template
open OracleCount.Patterns.Template.Tree Window Set

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern}
  {π Q : Pattern} {p : ι → Tree π.k} {q x : Tree π.k} {l r a b : ℝ}

def base (π : Pattern) (_ : Unit) : Pattern := π

def draw (π : Pattern) : Tree π.k → PTree (base π)
  | leaf => .leaf
  | node c => .node () fun j => draw π (c j)

def cell (Q : Pattern) (l r : ℝ) (j : Fin Q.k) : ℝ × ℝ :=
  (Q.knot l r j,Q.knot l r (j+1))

def slot (π : Pattern) : (q : Tree π.k) → ℝ → ℝ → q.Slot → ℝ × ℝ
  | leaf, l, r, _ => (l,r)
  | node c, l, r, ⟨j,i⟩ => slot π (c j) (π.knot l r j) (π.knot l r (j+1)) i

/-- The correspondence of slots with cells uses their positions as well
as their lengths. All the input geometry is on the unit interval. -/
def Represents (π : Pattern) (q : Tree π.k) (Q : Pattern) : Prop :=
  ∃ e : q.Slot ≃ Fin Q.k, ∀ j, slot π q 0 1 j = cell Q 0 1 (e j)

theorem Represents.nontrivial (h : Represents π q Q) : q ≠ leaf := by
  rintro rfl
  obtain ⟨e,_⟩ := h
  have : Nontrivial (Fin Q.k) := Fin.nontrivial_iff_two_le.mpr Q.two
  obtain ⟨i,hi⟩ := exists_ne (e ())
  exact hi (by rw [← e.apply_symm_apply i]; exact congrArg e (Unit.ext _ _))

theorem represents_base (π : Pattern) : Represents π (node fun _ => leaf) π := by
  let e : (node (fun _ : Fin π.k => leaf)).Slot ≃ Fin π.k :=
    ⟨fun i => i.1,fun j => ⟨j,()⟩,by rintro ⟨j,⟨⟩⟩; rfl,fun _ => rfl⟩
  exact ⟨e,by rintro ⟨j,⟨⟩⟩; rfl⟩

private theorem slot_affine (π : Pattern) (q : Tree π.k) (a d l r : ℝ) (j : q.Slot) :
    slot π q (a+d*l) (a+d*r) j =
      Prod.map (fun x => a+d*x) (fun x => a+d*x) (slot π q l r j) := by
  induction q generalizing l r with
  | leaf => rfl
  | node c ih =>
    obtain ⟨i,j⟩ := j
    simp only [slot,affine_knot,ih]

theorem slot_eq {e : q.Slot ≃ Fin Q.k}
    (h : ∀ j, slot π q 0 1 j = cell Q 0 1 (e j)) (l r : ℝ) (j : q.Slot) :
    slot π q l r j = cell Q l r (e j) := by
  have he := slot_affine π q l (r-l) 0 1 j
  rw [h] at he
  simpa only [cell,Prod.map,← affine_knot,mul_zero,add_zero,mul_one,add_sub_cancel] using he

theorem bins_fill (π : Pattern) (q : Tree π.k) (f : q.Slot → Tree π.k)
    (l r : ℝ) (z : ℝ × ℝ) :
    z ∈ (draw π (q.fill f)).bins l r ↔
      ∃ j, z ∈ (draw π (f j)).bins (slot π q l r j).1 (slot π q l r j).2 := by
  induction q generalizing l r with
  | leaf => exact ⟨fun h => ⟨(),h⟩,by rintro ⟨⟨⟩,h⟩; exact h⟩
  | node c ih =>
    rw [Tree.fill,draw,PTree.bins,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,_,hi⟩
      obtain ⟨j,hj⟩ := (ih i (fun j => f ⟨i,j⟩) _ _).mp hi
      exact ⟨⟨i,j⟩,hj⟩
    · rintro ⟨⟨i,j⟩,hj⟩
      exact ⟨i,Finset.mem_univ _,(ih i (fun j => f ⟨i,j⟩) _ _).mpr ⟨j,hj⟩⟩

theorem bins_graft {i : ι} {e : q.Slot ≃ Fin (S i).k}
    (h : ∀ j, slot π q 0 1 j = cell (S i) 0 1 (e j))
    (c : Fin (S i).k → PTree S) (f : q.Slot → Tree π.k)
    (hc : ∀ j l r, (draw π (f j)).bins l r = (c (e j)).bins l r) (l r : ℝ) :
    (draw π (q.fill f)).bins l r = (PTree.node i c).bins l r := by
  ext z
  rw [bins_fill,PTree.bins,Finset.mem_biUnion]
  simp only [slot_eq h,hc,cell,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,hj⟩
  · rintro ⟨i,hi⟩
    exact ⟨e.symm i,by rw [e.apply_symm_apply]; exact hi⟩

/-- A tree built from templates is exactly the expansion of an old tree. -/
theorem contract (hp : ∀ i, Represents π (p i) (S i)) (h : Builds p x) :
    ∃ t : PTree S, ∀ l r, (draw π x).bins l r = t.bins l r := by
  induction h with
  | leaf => exact ⟨.leaf,fun _ _ => rfl⟩
  | graft i f _ ih =>
    obtain ⟨e,he⟩ := hp i
    choose c hc using ih
    refine ⟨.node i (fun j => c (e.symm j)),bins_graft he _ f ?_⟩
    intro j l r
    rw [e.symm_apply_apply,hc]

theorem expand (hp : ∀ i, Represents π (p i) (S i)) (t : PTree S) :
    ∃ x, Builds p x ∧ ∀ l r, (draw π x).bins l r = t.bins l r := by
  induction t with
  | leaf => exact ⟨leaf,.leaf,fun _ _ => rfl⟩
  | node i c ih =>
    obtain ⟨e,he⟩ := hp i
    choose d hd hb using ih
    exact ⟨_,.graft i (fun j => d (e j)) (fun j => hd (e j)),
      bins_graft he c _ (fun j => hb (e j))⟩

theorem draw_in (h : π ∈ range T) (x : Tree π.k) :
    ∃ t : PTree T, ∀ l r, t.bins l r = (draw π x).bins l r := by
  obtain ⟨i,rfl⟩ := h
  induction x with
  | leaf => exact ⟨.leaf,fun _ _ => rfl⟩
  | node c ih =>
    choose d hd using ih
    exact ⟨.node i d,fun l r => by simp only [draw,PTree.bins,hd,base]; rfl⟩

theorem marks_eq {t : PTree S} {u : PTree T} (h : t.bins l r = u.bins l r) :
    t.marks l r = u.marks l r := by rw [PTree.marks,PTree.marks,h]

private theorem slot_path (π : Pattern) (q : Tree π.k) (l r : ℝ) (j : q.Slot)
    (h : Reach (base π) (slot π q l r j).1 (slot π q l r j).2 a b) :
    Reach (base π) l r a b := by
  induction q generalizing l r with
  | leaf => exact h
  | node c ih =>
    obtain ⟨i,j⟩ := j
    exact .down () i (ih i _ _ j h)

/-- A node reached by old splits is also reached by base splits. -/
theorem expand_path (hp : ∀ i, Represents π (p i) (S i)) (h : Reach S l r a b) :
    Reach (base π) l r a b := by
  induction h with
  | root => exact .root _ _
  | @down l r a b i j _ ih =>
    obtain ⟨e,he⟩ := hp i
    apply slot_path π (p i) l r (e.symm j)
    rw [slot_eq he,e.apply_symm_apply]
    exact ih

theorem affine_path (h : Reach S l r a b) (x d : ℝ) :
    Reach S (x+d*l) (x+d*r) (x+d*a) (x+d*b) := by
  induction h with
  | root => exact .root _ _
  | down i j _ ih =>
    apply Reach.down i j
    rw [affine_knot,affine_knot]
    exact ih

theorem path_bounds (h : Reach S l r a b) (hlr : l < r) : l ≤ a ∧ a < b ∧ b ≤ r := by
  induction h with
  | root => exact ⟨le_rfl,hlr,le_rfl⟩
  | down i j _ ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih ((S i).knot_lt hlr j)
    exact ⟨((S i).le_knot hlr.le _).trans h₁,h₂,h₃.trans ((S i).knot_le hlr.le j.isLt)⟩

#print axioms expand
#print axioms contract
#print axioms expand_path

end OracleCount.Patterns.Template
