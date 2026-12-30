module
public import Patterns.Basic
public import Count.Grid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # The intervals and logarithmic scales of ordered pattern trees

Basic geometry for the window criterion in oracle/notes/split-patterns.md,
section 7.1. No restriction is placed on the number of patterns.
-/

noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open Real Set

variable {ι : Type*} {S : ι → Pattern} {l r : ℝ}

namespace PTree

def bins : PTree S → ℝ → ℝ → Bins
  | .leaf, l, r => {(l,r)}
  | .node i c, l, r => Finset.univ.biUnion fun j =>
      (c j).bins ((S i).knot l r j) ((S i).knot l r (j+1))

/-- The bin of a piece inside the bins of the node. -/
theorem mem_node {i : ι} {c : Fin (S i).k → PTree S} (j : Fin (S i).k) {e : ℝ × ℝ}
    (he : e ∈ (c j).bins ((S i).knot l r j) ((S i).knot l r (j+1))) :
    e ∈ (PTree.node i c).bins l r := by
  rw [bins]
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩

end PTree

/-- The delays: minus the logarithms of all pieces. -/
def logSteps (S : ι → Pattern) : Set ℝ := {a | ∃ i j, a = -log ((S i).p j)}

theorem reach_log (T : PTree S) (hlr : l < r) {e : ℝ × ℝ} (he : e ∈ T.bins l r) :
    log (e.2-e.1) - log (r-l) ∈ AddSubgroup.closure (logSteps S) := by
  induction T generalizing l r with
  | leaf =>
    rw [PTree.bins,Finset.mem_singleton] at he
    subst he
    simp
  | node i d ih =>
    rw [PTree.bins] at he
    obtain ⟨j,_,he⟩ := Finset.mem_biUnion.mp he
    have h := ih j ((S i).knot_lt hlr j) he
    rw [(S i).knot_diff,log_mul ((S i).pos j).ne' (sub_pos.mpr hlr).ne'] at h
    have h' := sub_mem h (AddSubgroup.subset_closure (⟨i,j,rfl⟩ : -log ((S i).p j) ∈ logSteps S))
    convert h' using 1
    ring

theorem Pattern.knot_mono (Q : Pattern) (h : l ≤ r) : Monotone (Q.knot l r) :=
  fun _ _ hab => add_le_add_right (mul_le_mul_of_nonneg_right (Q.cut_mono hab)
    (sub_nonneg.mpr h)) _

theorem Pattern.piece_at (Q : Pattern) {x : ℝ} (hx : x ∈ Ico l r) :
    ∃ j : Fin Q.k, x ∈ Ico (Q.knot l r j) (Q.knot l r (j+1)) := by
  have ex : ∃ n : ℕ, x < Q.knot l r n := ⟨Q.k, by rw [Q.knot_top]; exact hx.2⟩
  have lo : Nat.find ex ≠ 0 := by
    intro h
    have := Nat.find_spec ex
    rw [h, Q.knot_zero] at this
    exact this.not_ge hx.1
  have hi : Nat.find ex ≤ Q.k := Nat.find_min' ex (by rw [Q.knot_top]; exact hx.2)
  refine ⟨⟨Nat.find ex - 1, by omega⟩, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
  · change x < Q.knot l r (Nat.find ex - 1 + 1)
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec ex

namespace PTree

variable (t : PTree S) {e f : ℝ × ℝ}

theorem inside (h : l < r) (he : e ∈ t.bins l r) : l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ r := by
  induction t generalizing l r with
  | leaf =>
    simp only [bins, Finset.mem_singleton] at he
    exact he.symm ▸ (show l ≤ l ∧ l < r ∧ r ≤ r from ⟨le_rfl,h,le_rfl⟩)
  | node i c ih =>
    rw [bins] at he
    obtain ⟨j,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨a,b,d⟩ := ih j ((S i).knot_lt h j) he
    exact ⟨((S i).le_knot h.le _).trans a,b,d.trans ((S i).knot_le h.le j.isLt)⟩

theorem cover {x : ℝ} (hx : x ∈ Ico l r) :
    ∃ e ∈ t.bins l r, x ∈ Ico e.1 e.2 := by
  induction t generalizing l r with
  | leaf => exact ⟨(l,r), by simp [bins], hx⟩
  | node i c ih =>
    obtain ⟨j,hj⟩ := (S i).piece_at hx
    obtain ⟨e,he,hx⟩ := ih j hj
    exact ⟨e,mem_node j he,hx⟩

theorem apart (h : l < r) (he : e ∈ t.bins l r) (hf : f ∈ t.bins l r) :
    e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1 := by
  induction t generalizing l r with
  | leaf =>
    simp only [bins, Finset.mem_singleton] at he hf
    exact Or.inl (he.trans hf.symm)
  | node i c ih =>
    rw [bins] at he hf
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hf
    have a := (c j).inside ((S i).knot_lt h j) hj
    have b := (c k).inside ((S i).knot_lt h k) hk
    rcases lt_trichotomy j k with h1|rfl|h1
    · exact Or.inr (Or.inl (a.2.2.trans (((S i).knot_mono h.le (show j.val+1 ≤ k.val from h1)).trans b.1)))
    · exact ih j ((S i).knot_lt h j) hj hk
    · exact Or.inr (Or.inr (b.2.2.trans (((S i).knot_mono h.le (show k.val+1 ≤ j.val from h1)).trans a.1)))

/-- Both endpoints are marked, also on the trivial tree. -/
def marks (l r : ℝ) : Set ℝ :=
  {x | x = l ∨ x = r ∨ ∃ e ∈ t.bins l r, x = e.1 ∨ x = e.2}

theorem gap (h : l < r) (he : e ∈ t.bins l r) {x : ℝ} (hx : x ∈ t.marks l r) :
    x ≤ e.1 ∨ e.2 ≤ x := by
  have a := t.inside h he
  rcases hx with rfl|rfl|⟨f,hf,hx⟩
  · exact Or.inl a.1
  · exact Or.inr a.2.2
  have b := t.inside h hf
  rcases t.apart h he hf with rfl|h'|h' <;> rcases hx with rfl|rfl <;> apply or_iff_not_imp_left.mpr <;>
    intro hn <;> linarith

end PTree

end OracleCount.Patterns
