module
public import Patterns.Visibility
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Tactic

/-! # A visible cut whose iterates fail the window test

See oracle/notes/split-patterns.md, section 7. Clipping a single bisection
gives a cut at one third. Repeated splits at one third cannot all be approximated.
-/

noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Third
open Real Set

def half (_ : Unit) : Pattern where
  k := 2
  p := fun _ => 1/2
  two := le_rfl
  pos _ := by norm_num
  sum := by norm_num [Fin.sum_univ_two]

def third : Pattern where
  k := 2
  p := ![1/3,2/3]
  two := le_rfl
  pos j := by fin_cases j <;> norm_num
  sum := by norm_num [Fin.sum_univ_two]

def menu (b : Bool) : Pattern := if b then third else half ()

def once : PTree menu := .node true fun _ => .leaf

private theorem binary_marks {ι : Type} {S : ι → Pattern} (i : ι) (h : (S i).k = 2)
    (l r : ℝ) : (PTree.node (S := S) i fun _ => .leaf).marks l r =
      {l, (S i).knot l r 1, r} := by
  ext x
  have e : (S i).knot l r 2 = r := by rw [← h, Pattern.knot_top]
  simp only [PTree.marks, mem_ofPred_eq, PTree.bins, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl|rfl|⟨f,⟨j,rfl⟩,hf⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · have hj := j.isLt
      have hj' : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj' with hj'|hj' <;> simp only [hj', Pattern.knot_zero, e] at hf <;> tauto
  · rintro (rfl|rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨_,⟨⟨0,(S i).kpos⟩,rfl⟩,Or.inr rfl⟩)
    · exact Or.inr (Or.inl rfl)

theorem cut_visible : Visible half (once.marks 0 1) := by
  intro δ hd
  refine ⟨-1/3,1,.node () (fun _ => .leaf),by norm_num,le_rfl,?_⟩
  rw [once,binary_marks true rfl,binary_marks () rfl]
  have h : (menu true).knot 0 1 1 = 1/3 := by
    have hx := (menu true).knot_diff (l := 0) (r := 1) ⟨0,by decide⟩
    change (menu true).knot 0 1 1 - (menu true).knot 0 1 0 = (1/3:ℝ)*(1-0) at hx
    rw [Pattern.knot_zero] at hx
    simpa using hx
  have g : (half ()).knot (-1/3) 1 1 = 1/3 := by
    have hx := (half ()).knot_diff (l := -1/3) (r := 1) ⟨0,by decide⟩
    change (half ()).knot (-1/3) 1 1 - (half ()).knot (-1/3) 1 0 = (1/2:ℝ)*(1- -1/3) at hx
    rw [Pattern.knot_zero] at hx
    linarith
  have he : clipMarks {(-1/3 : ℝ),1/3,1} = {0,1/3,1} := by
    ext x
    simp only [clipMarks,mem_ofPred_eq,mem_Icc,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro (rfl|rfl|⟨⟨hx,_⟩,rfl|rfl|rfl⟩) <;> norm_num at *
    · rintro (rfl|rfl|rfl) <;> norm_num
  rw [h,g,he]
  exact ⟨fun x hx => ⟨x,hx,by simpa⟩,fun x hx => ⟨x,hx,by simpa⟩⟩

theorem iterates_fail : ¬ Sees half menu := by
  intro h
  have le : delays half ≤ AddSubgroup.zmultiples (log 2) := by
    apply AddSubgroup.topologicalClosure_minimal _ _ AddSubgroup.isClosed_of_discreteTopology
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,j,rfl⟩
    change -log (1/2) ∈ _
    rw [one_div,log_inv,neg_neg]
    exact AddSubgroup.mem_zmultiples _
  have h3 := le (h.delay true ⟨0,by decide⟩)
  change -log (1/3) ∈ _ at h3
  rw [one_div,log_inv,neg_neg] at h3
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h3
  rw [zsmul_eq_mul] at hn
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have a : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have b : log 3 < 2 * log 2 := by
    have hx := log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
    rw [log_pow, Nat.cast_ofNat] at hx
    exact hx
  rcases le_or_gt n 1 with hn'|hn'
  · have hn1 : (n:ℝ) ≤ 1 := by exact_mod_cast hn'
    nlinarith
  · have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith

#print axioms cut_visible
#print axioms iterates_fail
end OracleCount.Patterns.Third
