module
public import Patterns.Visibility
import Mathlib.Tactic

/-! # Transferring a lower bound on interior blocks

See oracle/notes/split-patterns.md, section 7.1. Approximate a fixed
partition finely enough that distinct target marks cannot be confused.
Charge each target cell at its midpoint. This avoids taking a limit of
trees or selecting a measurable decomposition into blocks.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns

open Real Set
open scoped Topology
variable {ι κ : Type*} {S : ι → Pattern} {T : κ → Pattern}

namespace PTree
variable (t : PTree S) {l r : ℝ}

theorem fold_order {f g : ℝ → ℝ → ℝ}
    (h : ∀ e ∈ t.bins l r, f e.1 e.2 ≤ g e.1 e.2) :
    t.fold f l r ≤ t.fold g l r := by
  induction t generalizing l r with
  | leaf => exact h (l,r) (by simp [bins])
  | node i c ih =>
    rw [fold,fold]
    exact Finset.sum_le_sum fun j _ => ih j fun e he => h e (mem_node j he)

theorem fold_raise {f g : ℝ → ℝ → ℝ} {e : ℝ × ℝ}
    (h : ∀ a ∈ t.bins l r, f a.1 a.2 ≤ g a.1 a.2) (he : e ∈ t.bins l r) :
    g e.1 e.2 - f e.1 e.2 ≤ t.fold g l r - t.fold f l r := by
  induction t generalizing l r with
  | leaf =>
    rw [bins,Finset.mem_singleton] at he
    subst e
    exact le_rfl
  | node i c ih =>
    rw [bins] at he
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
    rw [fold,fold,← Finset.sum_sub_distrib]
    exact (ih j (fun a ha => h a (mem_node j ha)) hj).trans
      (Finset.single_le_sum (fun k _ => sub_nonneg.mpr
        ((c k).fold_order (fun a ha => h a (mem_node k ha)))) (Finset.mem_univ j))

/-- Move a potential difference through a tree, leaf by leaf. -/
theorem charge_le (F : ℝ → ℝ) (d : ℝ → ℝ → ℝ)
    (h : ∀ e ∈ t.bins l r, d e.1 e.2 ≤ F e.2 - F e.1) :
    t.fold d l r ≤ F r - F l := by
  induction t generalizing l r with
  | leaf => exact h (l,r) (by simp [bins])
  | node i c ih =>
    rw [fold]
    exact (Finset.sum_le_sum fun j _ => ih j fun e he => h e (mem_node j he)).trans_eq
      ((S i).telescope F l r)

theorem end_bins (l r : ℝ) :
    (∃ e ∈ t.bins l r, e.1 = l) ∧ (∃ e ∈ t.bins l r, e.2 = r) := by
  induction t generalizing l r with
  | leaf => exact ⟨⟨(l,r),by simp [bins],rfl⟩,⟨(l,r),by simp [bins],rfl⟩⟩
  | node i c ih =>
    let a : Fin (S i).k := ⟨0,(S i).kpos⟩
    let b : Fin (S i).k := ⟨(S i).k-1,by have := (S i).kpos; omega⟩
    obtain ⟨x,hx,ex⟩ := (ih a ((S i).knot l r a) ((S i).knot l r (a+1))).1
    obtain ⟨y,hy,ey⟩ := (ih b ((S i).knot l r b) ((S i).knot l r (b+1))).2
    exact ⟨⟨x,mem_node a hx,ex.trans (S i).knot_zero⟩,
      ⟨y,mem_node b hy,ey.trans (by rw [show b.val+1 = (S i).k from
        Nat.sub_add_cancel (S i).kpos,Pattern.knot_top])⟩⟩

theorem marks_child {i : ι} {c : Fin (S i).k → PTree S} (j : Fin (S i).k) :
    (c j).marks ((S i).knot l r j) ((S i).knot l r (j+1)) ⊆
      (PTree.node i c).marks l r := by
  obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := (c j).end_bins ((S i).knot l r j) ((S i).knot l r (j+1))
  rintro z (rfl|rfl|⟨e,he,hz⟩)
  · exact Or.inr (Or.inr ⟨x,mem_node j hx,Or.inl ex.symm⟩)
  · exact Or.inr (Or.inr ⟨y,mem_node j hy,Or.inr ey.symm⟩)
  · exact Or.inr (Or.inr ⟨e,mem_node j he,hz⟩)

theorem follows {x : ℝ} (hx : x ∈ t.marks 0 1) (hx' : x ∈ Ico (0:ℝ) 1) :
    ∃ e ∈ t.bins 0 1, e.1 = x := by
  obtain ⟨e,he,h₁,h₂⟩ := t.cover hx'
  exact ⟨e,he,le_antisymm h₁ ((t.gap zero_lt_one he hx).resolve_right h₂.not_ge)⟩

theorem marks_in {x : ℝ} (hx : x ∈ t.marks 0 1) : x ∈ Icc (0:ℝ) 1 := by
  rcases hx with rfl|rfl|⟨e,he,rfl|rfl⟩
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  · obtain ⟨a,b,c⟩ := t.inside zero_lt_one he
    exact ⟨a,b.le.trans c⟩
  · obtain ⟨a,b,c⟩ := t.inside zero_lt_one he
    exact ⟨a.trans b.le,c⟩

/-- A finite tree has a positive lower bound on leaf lengths. -/
theorem min_width : ∃ m > (0:ℝ), ∀ e ∈ t.bins 0 1, m ≤ e.2-e.1 := by
  obtain ⟨e,he,-⟩ := t.cover (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (t.bins 0 1)
    (fun e => e.2 - e.1) ⟨e,he⟩
  exact ⟨_,sub_pos.mpr (t.inside zero_lt_one ha).2.1,hmin⟩

theorem separated {m : ℝ} (hm : ∀ e ∈ t.bins 0 1, m ≤ e.2-e.1)
    {x y : ℝ} (hx : x ∈ t.marks 0 1) (hy : y ∈ t.marks 0 1) (h : x < y) :
    m ≤ y-x := by
  obtain ⟨e,he,rfl⟩ := t.follows hx ⟨(t.marks_in hx).1,h.trans_le (t.marks_in hy).2⟩
  exact (hm e he).trans (sub_le_sub ((t.gap zero_lt_one he hy).resolve_left h.not_ge) le_rfl)

end PTree

namespace Window
variable {u : PTree T} {d : ℝ → ℝ → ℝ} {x y : ℝ}

def paid (d : ℝ → ℝ → ℝ) (x a b : ℝ) := if (a+b)/2 ≤ x then d a b else 0

/-- Cumulative cost, charging each leaf at its midpoint. -/
def account (u : PTree T) (d : ℝ → ℝ → ℝ) (x : ℝ) := u.fold (paid d x) 0 1

theorem increase (hd : ∀ a b, a < b → 0 ≤ d a b) (h : x ≤ y)
    (e : ℝ × ℝ) (he : e ∈ u.bins 0 1) :
    paid d x e.1 e.2 ≤ paid d y e.1 e.2 := by
  have hh := hd _ _ (u.inside zero_lt_one he).2.1
  unfold paid
  split_ifs <;> linarith

theorem account_mono (u : PTree T) (hd : ∀ a b, a < b → 0 ≤ d a b) :
    Monotone (account u d) :=
  fun _ _ h => u.fold_order (increase hd h)

theorem account_jump (hd : ∀ a b, a < b → 0 ≤ d a b)
    {e : ℝ × ℝ} (he : e ∈ u.bins 0 1)
    (hx : x < (e.1+e.2)/2) (hy : (e.1+e.2)/2 ≤ y) :
    d e.1 e.2 ≤ account u d y - account u d x := by
  have h := u.fold_raise (increase hd (hx.le.trans hy)) he
  simp only [paid,hy,ite_true,hx.not_ge,ite_false,sub_zero] at h
  exact h

theorem account_right (u : PTree T) (d : ℝ → ℝ → ℝ) (hx : 1 ≤ x) :
    account u d x ≤ u.fold d 0 1 := by
  apply u.fold_order
  intro e he
  obtain ⟨_,a,b⟩ := u.inside zero_lt_one he
  unfold paid
  split <;> linarith

theorem account_left (u : PTree T) (d : ℝ → ℝ → ℝ) (hx : x ≤ 0) :
    0 ≤ account u d x := by
  have h : u.fold (fun _ _ => 0) 0 1 ≤ account u d x := by
    apply u.fold_order
    intro e he
    obtain ⟨a,b,_⟩ := u.inside zero_lt_one he
    unfold paid
    split <;> linarith
  have z (t : PTree T) (l r : ℝ) : t.fold (fun _ _ => 0) l r = 0 := by
    induction t generalizing l r with
    | leaf => rfl
    | node i c ih => simp only [PTree.fold,ih,Finset.sum_const_zero]
  rwa [z] at h

end Window

namespace Window

/-- The two consequences of a match needed inside any old subtree.
The second excludes interior target marks deep inside any old leaf.
The artificially added window endpoints need not be old knots. -/
structure Trace (u : PTree T) (δ : ℝ) (t : PTree S) (l r : ℝ) : Prop where
  near : ∀ y ∈ t.marks l r, y ∈ Icc (0:ℝ) 1 → ∃ x ∈ u.marks 0 1, |x-y| < δ
  gap : ∀ b ∈ t.bins l r, ∀ x ∈ u.marks 0 1, δ < x → x < 1-δ → x ≤ b.1 + δ ∨ b.2 - δ ≤ x

variable {u : PTree T} {t : PTree S} {δ m l r η γ : ℝ}

theorem trace_of_match (hl : l ≤ 0) (hr : 1 ≤ r)
    (h : Match (u.marks 0 1) (clipMarks (t.marks l r)) δ) : Trace u δ t l r := by
  refine ⟨fun y hy h' => h.only y (Or.inr (Or.inr ⟨h',hy⟩)), ?_⟩
  intro b hb x hx hx0 hx1
  obtain ⟨z,hz,hd⟩ := h.hit x hx
  rw [abs_lt] at hd
  have hz' : z ≤ b.1 ∨ b.2 ≤ z := by
    rcases hz with rfl|rfl|⟨_,hz⟩
    · linarith
    · linarith
    · exact t.gap (by linarith) hb hz
  rcases hz' with h'|h'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem Trace.child {i : ι} {c : Fin (S i).k → PTree S}
    (h : Trace u δ (.node i c) l r) (j : Fin (S i).k) :
    Trace u δ (c j) ((S i).knot l r j) ((S i).knot l r (j+1)) :=
  ⟨fun y hy => h.near y (PTree.marks_child j hy),
    fun b hb => h.gap b (PTree.mem_node j hb)⟩

/-- An old interval that is longer than twice the tolerance has its
ends near *different* marks. Its width is then at least m - 2δ. -/
theorem Trace.wide (h : Trace u δ t l r)
    (hm : ∀ e ∈ u.bins 0 1, m ≤ e.2-e.1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hδ : 0 < δ) (hw : 2*δ < r-l) :
    m-2*δ ≤ r-l := by
  obtain ⟨x,hx,dx⟩ := h.near l (Or.inl rfl) ⟨hl,by linarith⟩
  obtain ⟨y,hy,dy⟩ := h.near r (Or.inr (Or.inl rfl)) ⟨by linarith,hr⟩
  rw [abs_lt] at dx dy
  linarith [u.separated hm hx hy (by linarith)]

/-- Separation propagates all the way down a macroscopic old block. -/
theorem Trace.leaves (h : Trace u δ t l r)
    (hm : ∀ e ∈ u.bins 0 1, m ≤ e.2-e.1) (hδ : 0 < δ)
    (hη : 0 < η) (hf : ∀ i j, η ≤ (S i).p j)
    (hd : 2*δ < η*(m-2*δ))
    (hl : 0 ≤ l) (hr : r ≤ 1) (hw : 2*δ < r-l) :
    ∀ b ∈ t.bins l r, 2*δ < b.2-b.1 := by
  induction t generalizing l r with
  | leaf =>
    intro b hb
    rw [PTree.bins,Finset.mem_singleton] at hb
    subst b
    exact hw
  | node i c ih =>
    intro b hb
    rw [PTree.bins] at hb
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
    have lr : l < r := by linarith
    apply ih j (h.child j) (hl.trans ((S i).le_knot lr.le _))
      (((S i).knot_le lr.le j.isLt).trans hr) _ b hj
    rw [Pattern.knot_diff]
    exact hd.trans_le ((mul_le_mul_of_nonneg_left (h.wide hm hl hr hδ hw) hη.le).trans
      (mul_le_mul_of_nonneg_right (hf i j) (sub_pos.mpr lr).le))

/-- Inside a retained block the two nearby marks must be consecutive. -/
theorem Trace.pair (h : Trace u δ t l r)
    (hm : ∀ e ∈ u.bins 0 1, m ≤ e.2-e.1) (hδ : 0 < δ) (hd : 4*δ < m)
    (hl : 0 ≤ l) (hr : r ≤ 1) (lr : l < r)
    {b : ℝ × ℝ} (hb : b ∈ t.bins l r) (hw : 2*δ < b.2-b.1) :
    ∃ e ∈ u.bins 0 1, |b.1-e.1| < δ ∧ |b.2-e.2| < δ ∧
      b.1 < (e.1+e.2)/2 ∧ (e.1+e.2)/2 ≤ b.2 := by
  obtain ⟨a,c,d⟩ := t.inside lr hb
  obtain ⟨x,hx,dx⟩ := h.near b.1 (Or.inr (Or.inr ⟨b,hb,Or.inl rfl⟩)) ⟨by linarith, by linarith⟩
  obtain ⟨y,hy,dy⟩ := h.near b.2 (Or.inr (Or.inr ⟨b,hb,Or.inr rfl⟩)) ⟨by linarith, by linarith⟩
  rw [abs_lt] at dx dy
  have xy : x < y := by linarith
  obtain ⟨e,he,rfl⟩ := u.follows hx ⟨(u.marks_in hx).1,xy.trans_le (u.marks_in hy).2⟩
  have hey := (u.gap zero_lt_one he hy).resolve_left xy.not_ge
  have he' : e.2 ∈ u.marks 0 1 := Or.inr (Or.inr ⟨e,he,Or.inr rfl⟩)
  have hew := hm e he
  have hye : y ≤ e.2 := by
    by_contra! hy'
    have := u.separated hm he' hy hy'
    have a₀ := (u.marks_in hx).1
    have b₁ := (u.marks_in hy).2
    rcases h.gap b hb _ he' (by linarith) (by linarith) with h'|h' <;> linarith
  exact ⟨e,he,abs_lt.mpr ⟨by linarith,by linarith⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end Window

end OracleCount.Patterns
