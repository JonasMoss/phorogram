module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! # A finite test for occurrence in expansions

See oracle/notes/split-patterns.md, §8. Only the arity and the ordered
shapes enter the test. A slot is a path to a leaf of a template.
-/
@[expose] public section
namespace OracleCount.Patterns.Template

inductive Tree (k : ℕ) where
  | leaf
  | node (children : Fin k → Tree k)

variable {k : ℕ} {ι : Type}
open OracleCount.Patterns.Template.Tree

def treeEq : (x y : Tree k) → Decidable (x = y)
  | leaf, leaf => isTrue rfl
  | leaf, node _ => isFalse (by simp)
  | node _, leaf => isFalse (by simp)
  | node c, node d =>
    letI (j : Fin k) : Decidable (c j = d j) := treeEq (c j) (d j)
    decidable_of_iff (∀ j, c j = d j) (by simp [funext_iff])

instance : DecidableEq (Tree k) := treeEq

def Tree.parts : Tree k → Finset (Tree k)
  | leaf => {leaf}
  | node c => insert (node c) (Finset.univ.biUnion fun j => (c j).parts)

def Tree.Slot : Tree k → Type
  | leaf => Unit
  | node c => Σ j, (c j).Slot

def Tree.fill : (q : Tree k) → (q.Slot → Tree k) → Tree k
  | leaf, f => f ()
  | node c, f => node fun j => (c j).fill fun i => f ⟨j,i⟩

/-- Whole expansions, with independent old subtrees in the slots. -/
inductive Builds (p : ι → Tree k) : Tree k → Prop
  | leaf : Builds p .leaf
  | graft (i : ι) (f : (p i).Slot → Tree k) (h : ∀ j, Builds p (f j)) :
      Builds p ((p i).fill f)

def Occurs (p : ι → Tree k) (x : Tree k) : Prop :=
  ∃ y, Builds p y ∧ x ∈ y.parts

def Fits (p : ι → Tree k) (q x : Tree k) : Prop :=
  ∃ f : q.Slot → Tree k, (∀ j, Builds p (f j)) ∧ q.fill f = x

variable {p : ι → Tree k} {q x y : Tree k}

theorem self_part (x : Tree k) : x ∈ x.parts := by
  cases x <;> simp [Tree.parts]

theorem child_part {c : Fin k → Tree k} (j : Fin k) (h : x ∈ (c j).parts) :
    x ∈ (node c).parts := by
  rw [Tree.parts]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩)

theorem parts_trans (h : x ∈ y.parts) (g : q ∈ x.parts) : q ∈ y.parts := by
  induction y with
  | leaf =>
    simp [Tree.parts] at h
    exact h ▸ g
  | node c ih =>
    simp only [Tree.parts,Finset.mem_insert,Finset.mem_biUnion] at h
    rcases h with rfl|⟨j,_,hj⟩
    · exact g
    · exact child_part j (ih j hj)

theorem fits_leaf : Fits p leaf x ↔ Builds p x := by
  constructor
  · rintro ⟨f,h,rfl⟩
    exact h ()
  · intro h
    exact ⟨fun _ => x,fun _ => h,rfl⟩

theorem fits_node {c d : Fin k → Tree k} :
    Fits p (node c) (node d) ↔ ∀ j, Fits p (c j) (d j) := by
  constructor
  · rintro ⟨f,h,he⟩ j
    rw [Tree.fill,Tree.node.injEq] at he
    exact ⟨fun i => f ⟨j,i⟩,fun i => h ⟨j,i⟩,congrFun he j⟩
  · intro h
    unfold Fits at h
    choose f hf he using h
    exact ⟨fun i => f i.1 i.2,fun i => hf i.1 i.2,congrArg node (funext he)⟩

theorem fits_graft {i : ι} (h : Fits p (p i) x) : Builds p x := by
  obtain ⟨f,hf,rfl⟩ := h
  exact .graft i f hf

/-- Complete a matched part to a whole template, leaving the other slots bare. -/
theorem extend_fit (part : q ∈ y.parts) (h : Fits p q x) :
    ∃ z, Fits p y z ∧ x ∈ z.parts := by
  induction y with
  | leaf =>
    simp [Tree.parts] at part
    subst q
    exact ⟨x,h,self_part _⟩
  | node c ih =>
    simp only [Tree.parts,Finset.mem_insert,Finset.mem_biUnion] at part
    rcases part with rfl|⟨i,_,hi⟩
    · exact ⟨x,h,self_part _⟩
    have all (j : Fin k) : ∃ z, Fits p (c j) z ∧ (j = i → x ∈ z.parts) := by
      by_cases e : j = i
      · subst j
        obtain ⟨z,hz,g⟩ := ih i hi
        exact ⟨z,hz,fun _ => g⟩
      · exact ⟨_,⟨fun _ => leaf, fun _ => .leaf,rfl⟩,fun he => (e he).elim⟩
    choose d hd hd' using all
    exact ⟨node d,fits_node.mpr hd,child_part i (hd' i rfl)⟩

theorem part_fill (q : Tree k) (f : q.Slot → Tree k) (hf : ∀ j, Builds p (f j))
    (h : x ∈ (q.fill f).parts) :
    (∃ t ∈ q.parts, Fits p t x) ∨ ∃ i, x ∈ (f i).parts := by
  induction q with
  | leaf => exact Or.inr ⟨(),h⟩
  | node c ih =>
    rw [Tree.fill,Tree.parts,Finset.mem_insert] at h
    rcases h with rfl|h
    · exact Or.inl ⟨_,self_part (node c),f,hf,rfl⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    rcases ih j (fun i => f ⟨j,i⟩) (fun i => hf ⟨j,i⟩) hj with ⟨t,ht,g⟩|⟨i,hi⟩
    · exact Or.inl ⟨t,child_part j ht,g⟩
    · exact Or.inr ⟨⟨j,i⟩,hi⟩

variable [Fintype ι]

def parts (p : ι → Tree k) : Finset (Tree k) :=
  insert leaf (Finset.univ.biUnion fun i => (p i).parts)

theorem from_menu (i : ι) (h : q ∈ (p i).parts) : q ∈ parts p :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)

theorem occurs_iff : Occurs p x ↔ ∃ q ∈ parts p, Fits p q x := by
  constructor
  · rintro ⟨y,hy,h⟩
    induction hy with
    | leaf =>
      simp [Tree.parts] at h
      subst x
      exact ⟨leaf,Finset.mem_insert_self ..,fits_leaf.mpr .leaf⟩
    | graft i f hf ih =>
      rcases part_fill (p i) f hf h with ⟨t,ht,g⟩|⟨j,hj⟩
      · exact ⟨t,from_menu i ht,g⟩
      · exact ih j hj
  · rintro ⟨q,hq,h⟩
    simp only [parts,Finset.mem_insert,Finset.mem_biUnion] at hq
    rcases hq with rfl|⟨i,_,hi⟩
    · exact ⟨x,fits_leaf.mp h,self_part _⟩
    obtain ⟨z,hz,g⟩ := extend_fit hi h
    exact ⟨z,fits_graft hz,g⟩

abbrev State (k : ℕ) := Finset (Tree k)

def accepts (s : Fin k → State k) : Tree k → Bool
  | leaf => false
  | node c => decide (∀ j, c j ∈ s j)

/-- The leaf records a complete expansion. Every other entry records a
template part with each of its slots filled by a complete expansion. -/
def step (p : ι → Tree k) (s : Fin k → State k) : State k :=
  (parts p).filter fun q => if q = leaf then ∃ i, accepts s (p i) = true
    else accepts s q = true

def state (p : ι → Tree k) : Tree k → State k
  | leaf => {leaf}
  | node c => step p (fun j => state p (c j))

omit [Fintype ι] in
theorem builds_node {d : Fin k → Tree k} :
    Builds p (node d) ↔ ∃ i, Fits p (p i) (node d) := by
  refine ⟨?_,fun ⟨_,h⟩ => fits_graft h⟩
  generalize e : node d = x
  intro h
  cases h with
  | leaf => contradiction
  | graft i f h => exact ⟨i,f,h,rfl⟩

theorem state_spec (hp : ∀ i, p i ≠ leaf) (x q : Tree k) :
    q ∈ state p x ↔ q ∈ parts p ∧ Fits p q x := by
  induction x generalizing q with
  | leaf =>
    cases q with
    | leaf =>
      exact iff_of_true (Finset.mem_singleton_self _)
        ⟨Finset.mem_insert_self ..,fits_leaf.mpr .leaf⟩
    | node c => simp [state,Fits,Tree.fill]
  | node d ih =>
    have check (q : Tree k) (hq : q ∈ parts p) (hne : q ≠ leaf) :
        accepts (fun j => state p (d j)) q = true ↔ Fits p q (node d) := by
      cases q with
      | leaf => contradiction
      | node c =>
        have sub (j : Fin k) : c j ∈ parts p := by
          simp only [parts,Finset.mem_insert,Finset.mem_biUnion] at hq
          rcases hq with h|⟨i,_,hi⟩
          · contradiction
          · exact from_menu i (parts_trans hi (child_part j (self_part _)))
        simp only [accepts,decide_eq_true_eq,fits_node,ih,sub,true_and]
    rw [state,step,Finset.mem_filter]
    refine and_congr_right fun hq => ?_
    split
    · subst q
      rw [fits_leaf,builds_node]
      exact exists_congr fun i => check _ (from_menu i (self_part _)) (hp i)
    · exact check _ hq ‹_›

theorem state_nonempty (hp : ∀ i, p i ≠ leaf) (x : Tree k) :
    (state p x).Nonempty ↔ Occurs p x := by
  simp only [Finset.Nonempty,state_spec hp,occurs_iff]

theorem step_mono {s t : Fin k → State k} (h : ∀ j, s j ⊆ t j) :
    step p s ⊆ step p t := by
  have inc (q : Tree k) : accepts s q = true → accepts t q = true := by
    cases q with
    | leaf => simp [accepts]
    | node c =>
      simp only [accepts,decide_eq_true_eq]
      exact fun a j => h j (a j)
  intro q hq
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨hq,?_⟩
  by_cases e : q = leaf <;> simp only [e,ite_true,ite_false] at hq' ⊢
  · obtain ⟨i,hi⟩ := hq'
    exact ⟨i,inc _ hi⟩
  · exact inc _ hq'

/-- Skip any new state containing an already retained state. -/
def advance (p : ι → Tree k) (A : Finset (State k)) : Finset (State k) :=
  A ∪ ((Fintype.piFinset (fun _ : Fin k => A)).image (step p)).filter
    (fun s => ¬ ∃ t ∈ A, t ⊆ s)

def close (p : ι → Tree k) : ℕ → Finset (State k) → Finset (State k)
  | 0, A => A
  | n+1, A =>
    let B := advance p A
    if B = A then A else close p n B

def basis (p : ι → Tree k) : Finset (State k) :=
  close p (2^(parts p).card) {{leaf}}

def complete (p : ι → Tree k) : Bool := decide (∅ ∉ basis p)

def Sound (p : ι → Tree k) (A : Finset (State k)) : Prop :=
  {leaf} ∈ A ∧ ∀ s ∈ A, ∃ x, state p x = s

theorem sound_advance {A : Finset (State k)} (h : Sound p A) : Sound p (advance p A) := by
  refine ⟨Finset.mem_union_left _ h.1,?_⟩
  intro s hs
  rcases Finset.mem_union.mp hs with g|g
  · exact h.2 s g
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp g).1
  choose c hc using fun j => h.2 _ (Fintype.mem_piFinset.mp hd j)
  exact ⟨node c,by rw [state]; exact congrArg (step p) (funext hc)⟩

theorem sound_close {A : Finset (State k)} {n : ℕ} (h : Sound p A)
    (fuel : 2^(parts p).card < A.card + n) :
    Sound p (close p n A) ∧ advance p (close p n A) = close p n A := by
  induction n generalizing A with
  | zero =>
    have sub : A ⊆ (parts p).powerset := by
      intro s hs
      obtain ⟨x,rfl⟩ := h.2 s hs
      apply Finset.mem_powerset.mpr
      cases x with
      | leaf => exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
      | node c => exact Finset.filter_subset _ _
    have bound := Finset.card_le_card sub
    rw [Finset.card_powerset] at bound
    omega
  | succ n ih =>
    simp only [close]
    split
    · exact ⟨h,‹_›⟩
    · have sub : A ⊆ advance p A := Finset.subset_union_left
      have := Finset.card_lt_card (show A ⊂ advance p A from
        ⟨sub,fun rev => ‹advance p A ≠ A› (Finset.Subset.antisymm rev sub)⟩)
      exact ih (sound_advance h) (by omega)

theorem basis_spec : Sound p (basis p) ∧ advance p (basis p) = basis p := by
  apply sound_close
  · refine ⟨Finset.mem_singleton_self _,fun s hs => ⟨leaf,?_⟩⟩
    exact (Finset.mem_singleton.mp hs).symm
  · simp

theorem covered (x : Tree k) : ∃ s ∈ basis p, s ⊆ state p x := by
  induction x with
  | leaf => exact ⟨_,basis_spec.1.1,Finset.Subset.refl _⟩
  | node c ih =>
    choose d hd sub using ih
    have inc : step p d ⊆ state p (node c) := step_mono sub
    by_cases h : ∃ t ∈ basis p, t ⊆ step p d
    · obtain ⟨t,ht,ht'⟩ := h
      exact ⟨t,ht,ht'.trans inc⟩
    refine ⟨step p d,?_,inc⟩
    rw [← basis_spec.2]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨d,Fintype.mem_piFinset.mpr hd,rfl⟩,h⟩)

theorem complete_iff (hp : ∀ i, p i ≠ leaf) :
    complete p = true ↔ ∀ x, Occurs p x := by
  rw [complete,decide_eq_true_eq]
  constructor
  · intro h x
    obtain ⟨s,hs,g⟩ := covered (p := p) x
    apply (state_nonempty hp x).mp
    exact (Finset.ne_empty_iff_nonempty.mp (show s ≠ ∅ by rintro rfl; exact h hs)).mono g
  · intro h hbad
    obtain ⟨x,hx⟩ := basis_spec.1.2 _ hbad
    exact ((state_nonempty hp x).mpr (h x)).ne_empty hx

#print axioms complete_iff

namespace Example

def fork (x y : Tree 2) : Tree 2 := node fun j => if j.val = 0 then x else y
def half := fork leaf leaf
def both := fork half half
def two (i : Bool) := if i then fork half leaf else fork leaf half
def three : Option Bool → Tree 2
  | none => both
  | some i => two i

#guard !complete two
#guard complete three
#guard (state two both).card == 0
#guard complete (fun _ : Unit => node (fun _ : Fin 3 => leaf))
#guard !complete (fun _ : Unit => node (fun _ : Fin 3 => node (fun _ => leaf)))

end Example

end OracleCount.Patterns.Template
