module

public import PseudoRegular.RunGrid
import Mathlib.Tactic

/-! Exact finite-grid interpretation. Widths are listed from left to right.
A run contributes its price once, at its last bin. -/
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

def gridCost (c : ℕ → ℕ → ℝ) (i : ℕ) : List ℕ → ℝ
  | [] => 0
  | w :: ws => c i (i+w) + gridCost c (i+w) ws

def gridRuns : List ℕ → ℕ
  | [] => 0
  | w :: ws => gridRuns ws + if ws.head? = some w then 0 else 1

def gridObjective (c : ℕ → ℕ → ℝ) (s : ℝ) (ws : List ℕ) :=
  gridCost c 0 ws + s * gridRuns ws

theorem gridCost_append (c : ℕ → ℕ → ℝ) (i : ℕ) (xs ys : List ℕ) :
    gridCost c i (xs ++ ys) = gridCost c i xs + gridCost c (i+xs.sum) ys := by
  induction xs generalizing i with
  | nil => simp [gridCost]
  | cons x xs ih => simp [gridCost,ih,add_assoc]

theorem gridRuns_repeat (w : ℕ) {q : ℕ} (hq : 0 < q) (xs : List ℕ) :
    gridRuns (List.replicate q w ++ xs) = gridRuns xs + if xs.head? = some w then 0 else 1 := by
  induction q with
  | zero => contradiction
  | succ q ih =>
    rw [List.replicate_succ,List.cons_append,gridRuns]
    cases q with
    | zero => simp
    | succ n =>
      rw [ih (Nat.succ_pos _)]
      simp [List.replicate_succ]

theorem gridRuns_append_le (xs ys : List ℕ) :
    gridRuns (xs ++ ys) ≤ gridRuns xs + gridRuns ys := by
  induction xs with
  | nil => simp [gridRuns]
  | cons x xs ih =>
    rw [List.cons_append,gridRuns,gridRuns]
    cases xs with
    | nil =>
      simp only [List.nil_append,List.head?_nil,gridRuns,reduceCtorEq,↓reduceIte]
      split <;> omega
    | cons y ys' =>
      simp only [List.cons_append,List.head?_cons] at ih ⊢
      by_cases h : y = x <;> simp [h] at ih ⊢ <;> omega

private theorem first_run (w : ℕ) (ws : List ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∃ ys, w :: ws = List.replicate q w ++ ys ∧ ys.head? ≠ some w := by
  induction ws with
  | nil => exact ⟨1,by decide,[],rfl,by simp⟩
  | cons x xs ih =>
    by_cases h : x = w
    · subst x
      obtain ⟨q,hq,ys,hy,hend⟩ := ih
      exact ⟨q+1,by omega,ys,by rw [List.replicate_succ,List.cons_append,← hy],hend⟩
    · exact ⟨1,by decide,x :: xs,rfl,by simp [h]⟩

theorem gridCost_repeat (c : ℕ → ℕ → ℝ) (i w q : ℕ) :
    gridCost c i (List.replicate q w) = stretch c i w q := by
  induction q generalizing i with
  | zero => simp [gridCost,stretch]
  | succ q ih =>
    rw [List.replicate_succ,gridCost,ih,stretch,stretch,Finset.sum_range_succ',add_comm]
    congr 1
    · exact Finset.sum_congr rfl (fun k _ => by congr 1 <;> ring)
    · simp

/-- Extending an arbitrary prefix by an actual partition cannot beat the
dynamic program. The price here may have either sign. -/
theorem opt_run_extension (c : ℕ → ℕ → ℝ) (s : ℝ) (i : ℕ) (ws : List ℕ)
    (hw : ∀ w ∈ ws, 0 < w) :
    opt (fun j k => runEdge c j k + s) (i + ws.sum) ≤
      opt (fun j k => runEdge c j k + s) i + gridCost c i ws + s * gridRuns ws := by
  generalize hlen : ws.length = N
  induction N using Nat.strong_induction_on generalizing i ws with
  | ind N ih =>
    cases ws with
    | nil => simp [gridCost,gridRuns]
    | cons w ws =>
      have hp := hw w List.mem_cons_self
      obtain ⟨q,hq,ys,hy,hend⟩ := first_run w ws
      have hlt : ys.length < (w :: ws).length := by
        rw [hy,List.length_append,List.length_replicate]
        omega
      have hys : ∀ y ∈ ys, 0 < y := by
        intro y h
        exact hw y (by rw [hy]; exact List.mem_append_right _ h)
      have hs := ih ys.length (hlt.trans_eq hlen) (i+q*w) ys hys rfl
      have hu := opt_le (fun j k => runEdge c j k + s) (i := i) (j := i+q*w)
        (by exact Nat.lt_add_of_pos_right (Nat.mul_pos hq hp))
      have he := runEdge_le c (i := i) hp hq rfl
      rw [hy,gridCost_append,gridCost_repeat,gridRuns_repeat w hq,ite_eq_right hend,
        List.sum_append,List.sum_replicate,smul_eq_mul,← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
      linarith only [hs,hu,he]

theorem opt_run_le (c : ℕ → ℕ → ℝ) (s : ℝ) {ws : List ℕ}
    (hw : ∀ w ∈ ws, 0 < w) :
    opt (fun i j => runEdge c i j + s) ws.sum ≤ gridObjective c s ws := by
  simpa [opt_zero,gridObjective] using opt_run_extension c s 0 ws hw

/-- At nonnegative prices the grid optimum is attained by actual maximal runs.
If the last two recorded stretches join, the objective can only decrease. -/
theorem opt_run_eq (c : ℕ → ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    ∃ ws : List ℕ, (∀ w ∈ ws, 0 < w) ∧ ws.sum = m ∧
      opt (fun i j => runEdge c i j + s) m = gridObjective c s ws := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨[],by simp,by simp,by simp [opt_zero,gridObjective,gridCost,gridRuns]⟩
    obtain ⟨i,hi,hi'⟩ := opt_eq (fun j k => runEdge c j k + s) hm
    obtain ⟨w,q,hw,hq,hm',he⟩ := runEdge_eq c hi
    obtain ⟨xs,hxs,hxi,hopt⟩ := ih i hi
    have hp : ∀ y ∈ xs ++ List.replicate q w, 0 < y := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hxs y hy
      · rwa [(List.mem_replicate.mp hy).2]
    have hsum : (xs ++ List.replicate q w).sum = m := by
      rw [List.sum_append,hxi,List.sum_replicate,smul_eq_mul,hm']
    refine ⟨_,hp,hsum,le_antisymm (by simpa only [hsum] using opt_run_le c s hp) ?_⟩
    have hrun := gridRuns_append_le xs (List.replicate q w)
    have hrep : gridRuns (List.replicate q w) = 1 := by
      simpa [gridRuns] using gridRuns_repeat w hq []
    rw [hrep] at hrun
    have hl : (gridRuns (xs ++ List.replicate q w):ℝ) ≤ gridRuns xs + (1:ℝ) := by
      exact_mod_cast hrun
    rw [hi',hopt,he,gridObjective,gridObjective,gridCost_append,hxi,zero_add,gridCost_repeat]
    linarith [mul_le_mul_of_nonneg_left hl hs]

end OracleCount.PseudoRegular
