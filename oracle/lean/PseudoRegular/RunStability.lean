module

public import PseudoRegular.RunCell
import Mathlib.Tactic

/-! A uniform error per bin changes the run optimum by at most grid size times error. -/
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

private theorem opt_le_error {c d : ℕ → ℕ → ℝ} {m : ℕ} {e s : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : ∀ i j, i < j → j ≤ m → c i j - d i j ≤ e) :
    opt (fun i j => runEdge c i j + s) m - opt (fun i j => runEdge d i j + s) m ≤ m*e := by
  have aux (i : ℕ) (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) (hm : i+ws.sum ≤ m) :
      gridCost c i ws - gridCost d i ws ≤ (ws.sum:ℝ)*e := by
    induction ws generalizing i with
    | nil => simp [gridCost]
    | cons w ws ih =>
      have hp := hw w List.mem_cons_self
      rw [List.sum_cons,← Nat.add_assoc] at hm
      have h1 := h i (i+w) (by omega) (by omega)
      have h2 := ih (i+w) (fun v hv => hw v (List.mem_cons_of_mem _ hv)) hm
      have h3 : (1:ℝ) ≤ w := by exact_mod_cast hp
      simp only [gridCost,List.sum_cons,Nat.cast_add]
      linarith [mul_le_mul_of_nonneg_right h3 he]
  obtain ⟨ws,hw,rfl,hv⟩ := opt_run_eq d hs m
  rw [hv]
  refine (sub_le_sub (opt_run_le c s hw) le_rfl).trans ?_
  rw [gridObjective,gridObjective,add_sub_add_right_eq_sub]
  exact aux 0 ws hw (by simp)

theorem runOpt_lip {c d : ℕ → ℕ → ℝ} {m : ℕ} {e s : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : ∀ i j, i < j → j ≤ m → |c i j - d i j| ≤ e) :
    |opt (fun i j => runEdge c i j + s) m - opt (fun i j => runEdge d i j + s) m| ≤ m*e := by
  rw [abs_sub_le_iff]
  exact ⟨opt_le_error hs he fun i j hi hj => (le_abs_self _).trans (h i j hi hj),
    opt_le_error hs he fun i j hi hj =>
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact h i j hi hj)⟩

end OracleCount.PseudoRegular
