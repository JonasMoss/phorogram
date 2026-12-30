module
public import Patterns.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Grouping consecutive midpoint splits

See oracle/notes/split-patterns.md, section 6. A template with three through
five leaves is one old pattern. Adding the two-leaf template creates exactly
one extra partition. We compare sums for an arbitrary interval cost.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Grouping

inductive Shape
  | tip
  | fork (a b : Shape)
  deriving DecidableEq

abbrev Cost := ℝ → ℝ → ℝ
def split (f g : Cost) : Cost := fun l r => f l ((l+r)/2) + g ((l+r)/2) r

namespace Shape

@[implicit_reducible] def size : Shape → ℕ
  | tip => 1
  | fork a b => a.size + b.size

theorem size_pos (a : Shape) : 0 < a.size := by
  induction a <;> simp only [size] <;> omega

theorem bounded (n : ℕ) : {a : Shape | a.size ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton tip).subset
    intro a ha
    exact False.elim (a.size_pos.not_ge ha)
  | succ n ih =>
    refine ((ih.prod ih).image (fun p => fork p.1 p.2) |>.insert tip).subset ?_
    rintro (_ | ⟨a,b⟩) h
    · exact Set.mem_insert _ _
    · change a.size + b.size ≤ n+1 at h
      have ha := a.size_pos
      have hb := b.size_pos
      exact Or.inr ⟨(a,b), show a.size ≤ n ∧ b.size ≤ n by omega, rfl⟩

def weight : (s : Shape) → Fin s.size → ℝ
  | tip => fun _ => 1
  | fork a b => Fin.append (fun j => a.weight j / 2) (fun j => b.weight j / 2)

theorem pos (s : Shape) (i : Fin s.size) : 0 < s.weight i := by
  induction s with
  | tip => exact one_pos
  | fork a b ih jh =>
    change Fin (a.size + b.size) at i
    rw [weight]
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact half_pos (ih j)
    · intro j
      rw [Fin.append_right]
      exact half_pos (jh j)

theorem total (s : Shape) : ∑ j, s.weight j = 1 := by
  induction s with
  | tip => change (∑ _ : Fin 1, (1:ℝ)) = 1; simp
  | fork a b ih jh =>
    erw [weight, Fin.sum_univ_add (a := a.size) (b := b.size)]
    simp only [Fin.append_left, Fin.append_right, div_eq_mul_inv, ← Finset.sum_mul, ih, jh]
    norm_num

def pattern (s : Shape) (h : 2 ≤ s.size) : Pattern :=
  ⟨s.size, s.weight, h, s.pos, s.total⟩

def edge (s : Shape) (i : ℕ) : ℝ := ∑ j : Fin s.size, if j.val < i then s.weight j else 0

theorem cut (s : Shape) (h : 2 ≤ s.size) (i : ℕ) : (s.pattern h).cut i = s.edge i := by
  unfold Pattern.cut
  rw [Finset.sum_filter]
  rfl

theorem edge_left (a b : Shape) (i : ℕ) (h : i ≤ a.size) :
    (fork a b).edge i = a.edge i / 2 := by
  unfold edge
  erw [weight, Fin.sum_univ_add (a := a.size) (b := b.size)]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have hh (j : Fin b.size) : ¬a.size + j.val < i := by omega
  simp [hh, div_eq_mul_inv, Finset.sum_mul, ite_mul]

theorem edge_right (a b : Shape) (i : ℕ) :
    (fork a b).edge (a.size+i) = 1/2 + b.edge i / 2 := by
  unfold edge
  erw [weight, Fin.sum_univ_add (a := a.size) (b := b.size)]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have hh (j : Fin a.size) : j.val < a.size + i := by omega
  simp only [hh, ite_true, Nat.add_lt_add_iff_left, div_eq_mul_inv, ← Finset.sum_mul, a.total]
  simp [Finset.sum_mul, ite_mul]

def eval (s : Shape) (c : Fin s.size → Cost) : Cost := fun l r =>
  ∑ j : Fin s.size, c j (l+s.edge j*(r-l)) (l+s.edge (j+1)*(r-l))

theorem eval_tip (c : Fin tip.size → Cost) : tip.eval c = c ⟨0, by decide⟩ := by
  funext l r
  unfold eval
  erw [Fin.sum_univ_one]
  have e : tip.edge 1 = 1 := by simpa [edge, size] using tip.total
  have z : tip.edge 0 = 0 := by simp [edge]
  simp [e,z]

theorem eval_fork (a b : Shape) (c : Fin (a.size+b.size) → Cost) :
    (fork a b).eval c = split (a.eval (fun j => c (Fin.castAdd b.size j)))
      (b.eval (fun j => c (Fin.natAdd a.size j))) := by
  funext l r
  unfold split eval
  erw [Fin.sum_univ_add (a := a.size) (b := b.size)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_castAdd, edge_left _ _ _ j.isLt.le, edge_left _ _ _ j.isLt]
    congr 1 <;> ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_natAdd, Nat.add_assoc, edge_right, edge_right]
    congr 1 <;> ring

end Shape

open Shape
abbrev Menu (n : ℕ) := {s : Shape // n ≤ s.size ∧ s.size ≤ 5}

instance (n : ℕ) : Finite (Menu n) :=
  (show {s : Shape | n ≤ s.size ∧ s.size ≤ 5}.Finite from
    (bounded 5).subset fun _ h => h.2).to_subtype

def old (s : Menu 3) := s.val.pattern (by have := s.property.1; omega)
def enlarged (s : Menu 2) := s.val.pattern s.property.1

def half := fork tip tip
def quarters := fork half half

instance : Nonempty (Menu 3) := ⟨⟨quarters, by decide⟩⟩
instance : Nonempty (Menu 2) := ⟨⟨half, by decide⟩⟩

theorem fold_node (s : Shape) (h : 2 ≤ s.size) (c : Fin s.size → Cost) (l r : ℝ) :
    (∑ j : Fin s.size, c j ((s.pattern h).knot l r j) ((s.pattern h).knot l r (j+1))) =
      s.eval c l r := by
  simp only [Pattern.knot, Shape.cut, Shape.eval]

/-- A partially assembled template, with old trees at the frontier. -/
def Chunk (d : Cost) (s : Shape) (f : Cost) : Prop :=
  ∃ c : Fin s.size → PTree old, s.eval (fun j => (c j).fold d) = f

def Makes (d f : Cost) : Prop := ∃ t : PTree old, t.fold d = f
variable {d f g : Cost} {a b : Shape}

theorem Makes.open_tip (h : Makes d f) : Chunk d tip f := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨fun _ => t, eval_tip _⟩

theorem Chunk.pair (ha : Chunk d a f) (hb : Chunk d b g) :
    Chunk d (fork a b) (split f g) := by
  obtain ⟨ca,rfl⟩ := ha
  obtain ⟨cb,rfl⟩ := hb
  refine ⟨Fin.append ca cb, ?_⟩
  erw [eval_fork]
  simp only [Fin.append_left, Fin.append_right]

theorem Chunk.close (h : Chunk d a f) (lo : 3 ≤ a.size) (hi : a.size ≤ 5) :
    Makes d f := by
  obtain ⟨c,rfl⟩ := h
  refine ⟨.node ⟨a,lo,hi⟩ c, ?_⟩
  funext l r
  exact fold_node a (by omega) (fun j => (c j).fold d) l r

inductive Binary (d : Cost) : Cost → Prop
  | stop : Binary d d
  | join {f g : Cost} : Binary d f → Binary d g → Binary d (split f g)

theorem Binary.eval (s : Shape) (c : Fin s.size → Cost) (hc : ∀ i, Binary d (c i)) :
    Binary d (s.eval c) := by
  induction s with
  | tip => rw [eval_tip]; exact hc _
  | fork a b ih jh =>
    erw [eval_fork]
    exact .join (ih _ fun _ => hc _) (jh _ fun _ => hc _)

theorem expand (t : PTree enlarged) (d : Cost) : Binary d (t.fold d) := by
  induction t with
  | leaf => exact .stop
  | node i c ih =>
    have e : (PTree.node i c).fold d = i.val.eval (fun j => (c j).fold d) := by
      funext l r
      rw [PTree.fold]
      exact fold_node i.val i.property.1 (fun j => (c j).fold d) l r
    rw [e]
    exact Binary.eval _ _ ih

theorem Binary.small (h : Binary d f) : ∃ s : Shape, s.size ≤ 2 ∧ Chunk d s f := by
  induction h with
  | stop => exact ⟨tip, by decide, Makes.open_tip ⟨.leaf, rfl⟩⟩
  | join _ _ ih jh =>
    obtain ⟨a,ha,A⟩ := ih
    obtain ⟨b,hb,B⟩ := jh
    by_cases h : (fork a b).size ≤ 2
    · exact ⟨_, h, A.pair B⟩
    · exact ⟨tip, by decide, ((A.pair B).close (by omega)
        (show a.size + b.size ≤ 5 by omega)).open_tip⟩

theorem Binary.expose (hf : Binary d f) (hg : Binary d g) :
    ∃ s : Shape, 2 ≤ s.size ∧ s.size ≤ 4 ∧ Chunk d s (split f g) := by
  obtain ⟨a,ha,A⟩ := hf.small
  obtain ⟨b,hb,B⟩ := hg.small
  have l := a.size_pos
  have r := b.size_pos
  exact ⟨fork a b, by rw [size]; omega, by rw [size]; omega, A.pair B⟩

/-- If both chunks closed, reopen one nontrivial child to finish the root. -/
theorem Binary.repack (h : Binary d f) : Makes d f ∨ f = split d d := by
  cases h with
  | stop => exact Or.inl ⟨.leaf, rfl⟩
  | @join l r hl hr =>
    obtain ⟨a,ha,A⟩ := hl.small
    obtain ⟨b,hb,B⟩ := hr.small
    by_cases h : 3 ≤ a.size+b.size
    · exact Or.inl ((A.pair B).close h (show a.size+b.size ≤ 5 by omega))
    have lpos := a.size_pos
    have rpos := b.size_pos
    cases hl with
    | join x y =>
      obtain ⟨s,h1,h2,E⟩ := x.expose y
      exact Or.inl ((E.pair B).close (show 3 ≤ s.size+b.size by omega)
        (show s.size+b.size ≤ 5 by omega))
    | stop =>
      cases hr with
      | stop => exact Or.inr rfl
      | join x y =>
        obtain ⟨s,h1,h2,E⟩ := x.expose y
        exact Or.inl ((A.pair E).close (show 3 ≤ a.size+s.size by omega)
          (show a.size+s.size ≤ 5 by omega))

theorem repack (d : Cost) (t : PTree enlarged) :
    (∃ u : PTree old, u.fold d = t.fold d) ∨ t.fold d = split d d := (expand t d).repack

theorem missing (t : PTree old) (l r : ℝ) :
    t.fold (fun _ _ => 1) l r ≠ 2 := by
  suffices t.fold (fun _ _ => 1) l r = 1 ∨ 3 ≤ t.fold (fun _ _ => 1) l r by
    rcases this with h|h <;> linarith
  induction t generalizing l r with
  | leaf => exact Or.inl rfl
  | node i c ih =>
    right
    rw [PTree.fold]
    calc
      (3:ℝ) ≤ ∑ _ : Fin (old i).k, (1:ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact_mod_cast (show 3 ≤ (old i).k from i.property.1)
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        rcases ih j ((old i).knot l r j) ((old i).knot l r (j+1)) with h|h <;> linarith

def includeOld (i : Menu 3) : Menu 2 :=
  ⟨i.val, le_trans (by decide : 2 ≤ 3) i.property.1, i.property.2⟩

theorem inclusion (t : PTree old) (d : Cost) :
    ∃ u : PTree enlarged, u.fold d = t.fold d := by
  induction t with
  | leaf => exact ⟨.leaf, rfl⟩
  | node i c ih =>
    choose b hb using ih
    refine ⟨.node (includeOld i) b, ?_⟩
    funext l r
    change (∑ j, (b j).fold d ((old i).knot l r j) ((old i).knot l r (j+1))) = _
    rw [PTree.fold]
    exact Finset.sum_congr rfl fun j _ => by rw [hb]

def two : PTree enlarged := .node ⟨half, by decide⟩ (fun _ => .leaf)
def four : PTree old := .node ⟨quarters, by decide⟩ (fun _ => .leaf)

theorem two_fold (d : Cost) : two.fold d = split d d := by
  have eq : two.fold d = half.eval (fun _ => d) := by
    funext l r
    exact fold_node half (by decide) (fun _ => d) l r
  rw [eq, half, eval_fork, eval_tip]

theorem four_fold (d : Cost) : four.fold d = split (split d d) (split d d) := by
  have eq : four.fold d = quarters.eval (fun _ => d) := by
    funext l r
    exact fold_node quarters (by decide) (fun _ => d) l r
  rw [eq, quarters, half]
  simp only [eval_fork, eval_tip]

end OracleCount.Patterns.Grouping
