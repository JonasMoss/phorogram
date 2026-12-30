module
public import Patterns.Template
import Mathlib.Tactic

/-! # The fewest templates covering every tree

See oracle/notes/split-patterns.md, §8. Force each nonempty subset of
children by repeating it down the tree. Templates of depth two suffice.
-/
@[expose] public section
namespace OracleCount.Patterns.Template
open OracleCount.Patterns.Template.Tree

variable {k : ℕ} {ι : Type} {p : ι → Tree k}

def once (k : ℕ) : Tree k := node fun _ => leaf

/-- Children split immediately below the root. -/
def branches : Tree k → Finset (Fin k)
  | leaf => ∅
  | node c => Finset.univ.filter fun i => c i ≠ leaf

def repeatOn (A : Finset (Fin k)) : ℕ → Tree k
  | 0 => leaf
  | n+1 => node fun j => if j ∈ A then repeatOn A n else leaf

theorem repeat_succ_ne (A : Finset (Fin k)) (n : ℕ) : repeatOn A (n+1) ≠ leaf := by
  simp [repeatOn]

private theorem fits_tip {q : Tree k} (h : Fits p q leaf) : q = leaf := by
  cases q with
  | leaf => rfl
  | node c => simp [Fits,Tree.fill] at h

/-- If the root configuration is absent, no positive number of levels
can close to a whole expansion. -/
theorem no_whole (hp : ∀ i, p i ≠ leaf) (ho : ∀ i, p i ≠ once k)
    {A : Finset (Fin k)} (absent : ∀ i, branches (p i) ≠ A) (n : ℕ) :
    ¬ Builds p (repeatOn A (n+1)) := by
  induction n with
  | zero =>
    rw [repeatOn,builds_node]
    rintro ⟨i,hi⟩
    cases e : p i with
    | leaf => exact hp i e
    | node c =>
      rw [e,fits_node] at hi
      apply ho i
      rw [e,once]
      exact congrArg node (funext fun j => fits_tip (by simpa [repeatOn] using hi j : Fits p (c j) leaf))
  | succ n ih =>
    rw [repeatOn,builds_node]
    rintro ⟨i,hi⟩
    cases e : p i with
    | leaf => exact hp i e
    | node c =>
      rw [e,fits_node] at hi
      apply absent i
      rw [e,branches]
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases h : j ∈ A
      · refine iff_of_true (fun he => ih (fits_leaf.mp ?_)) h
        simpa only [he,ite_eq_left h] using hi j
      · exact iff_of_false (not_not.mpr (fits_tip (by simpa only [ite_eq_right h] using hi j :
          Fits p (c j) leaf))) h

/-- Follow one fixed child to measure how far a template part can reach. -/
def run (j : Fin k) : Tree k → ℕ
  | leaf => 0
  | node c => run j (c j) + 1

theorem run_le {A : Finset (Fin k)} {j : Fin k} (hj : j ∈ A)
    (none : ∀ n, ¬ Builds p (repeatOn A (n+1))) (q : Tree k) (n : ℕ)
    (h : Fits p q (repeatOn A n)) : n ≤ run j q := by
  induction q generalizing n with
  | leaf =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (none n (fits_leaf.mp h)).elim
  | node c ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [repeatOn,fits_node] at h
      exact Nat.succ_le_succ (ih j n (by simpa only [ite_eq_left hj] using h j))

abbrev Choice (k : ℕ) := {A : Finset (Fin k) // A.Nonempty}

theorem choices_card (k : ℕ) : Fintype.card (Choice k) = 2^k - 1 := by
  classical
  simp only [Choice,← Finset.ne_empty_iff_nonempty]
  rw [Fintype.card_subtype_compl (fun A : Finset (Fin k) => A = ∅)]
  simp

theorem necessary [Finite ι] (hp : ∀ i, p i ≠ leaf) (ho : ∀ i, p i ≠ once k)
    (all : ∀ x, Occurs p x) (A : Choice k) : ∃ i, branches (p i) = A.val := by
  let := Fintype.ofFinite ι
  by_contra! absent
  obtain ⟨j,hj⟩ := A.property
  let n := (parts p).sup (run j)
  obtain ⟨q,hq,h⟩ := occurs_iff.mp (all (repeatOn A.val (n+1)))
  have hle : run j q ≤ n := Finset.le_sup (f := run j) hq
  exact Nat.not_succ_le_self n ((run_le hj (no_whole hp ho absent) q _ h).trans hle)

theorem lower [Fintype ι] (hp : ∀ i, p i ≠ leaf) (ho : ∀ i, p i ≠ once k)
    (all : ∀ x, Occurs p x) : 2^k - 1 ≤ Fintype.card ι := by
  choose f hf using necessary hp ho all
  rw [← choices_card]
  exact Fintype.card_le_of_injective f fun i j e =>
    Subtype.ext ((hf i).symm.trans ((congrArg (fun a => branches (p a)) e).trans (hf j)))

def double (A : Choice k) : Tree k :=
  node fun j => if j ∈ A.val then once k else leaf

theorem double_ne (A : Choice k) : double A ≠ once k := by
  obtain ⟨j,hj⟩ := A.property
  intro h
  have e := congrFun (Tree.node.inj h) j
  simp [hj,once] at e

theorem double_inj : Function.Injective (double (k := k)) := by
  intro A B h
  apply Subtype.ext
  ext j
  have e := congrFun (Tree.node.inj h) j
  by_cases ha : j ∈ A.val <;> by_cases hb : j ∈ B.val <;> simp_all [once]

/-- One exposed root or a whole expansion. -/
theorem group (x : Tree k) : Builds double x ∨ Fits double (once k) x := by
  classical
  induction x with
  | leaf => exact Or.inl .leaf
  | node c ih =>
    let A := Finset.univ.filter (fun j => ¬ Builds double (c j))
    by_cases h : A.Nonempty
    · left
      apply fits_graft (i := (⟨A,h⟩ : Choice k))
      rw [double,fits_node]
      intro j
      by_cases hj : Builds double (c j)
      · simpa [A,hj] using (fits_leaf.mpr hj)
      · simpa [A,hj] using (ih j).resolve_left hj
    · right
      apply fits_node.mpr
      intro j
      exact fits_leaf.mpr (by by_contra hn; exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩)

theorem sufficient (hk : 0 < k) (x : Tree k) : Occurs double x := by
  rcases group x with h|h
  · exact ⟨x,h,self_part _⟩
  let j : Fin k := ⟨0,hk⟩
  let A : Choice k := ⟨{j},Finset.singleton_nonempty _⟩
  apply occurs_iff.mpr
  refine ⟨once k,from_menu A ?_,h⟩
  apply child_part j
  simpa [A] using self_part (once k)

#print axioms lower
#print axioms sufficient

end OracleCount.Patterns.Template
