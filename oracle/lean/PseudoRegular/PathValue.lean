module

public import PseudoRegular.GridEmbed
public import PseudoRegular.PathLaw
import Mathlib.Tactic

/-! The continuum path value is a lower bound for each finite grid. -/
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

def pathValue (s a b H : ℝ) (w : ℝ → ℝ) :=
  ⨅ B : {B : Bins // FreePartition B}, (∑ e ∈ B.val, pathCost a b H w e) + s*runs B.val

variable {s a b H : ℝ} {m : ℕ}

theorem pathObjective_nonneg (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) (w : ℝ → ℝ)
    {B : Bins} (h : FreePartition B) :
    0 ≤ (∑ e ∈ B, pathCost a b H w e) + s*runs B := by
  refine add_nonneg (Finset.sum_nonneg fun e he => ?_) (by positivity)
  have := sub_pos.mpr (h.proper _ he).2.1
  unfold pathCost
  positivity

theorem pathValue_nonneg (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) (w : ℝ → ℝ) :
    0 ≤ pathValue s a b H w :=
  Real.iInf_nonneg fun B => pathObjective_nonneg hs hb hH w B.2

theorem pathValue_le (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) (w : ℝ → ℝ)
    {B : Bins} (h : FreePartition B) :
    pathValue s a b H w ≤ (∑ e ∈ B, pathCost a b H w e) + s*runs B :=
  ciInf_le (f := fun P : {P : Bins // FreePartition P} =>
    (∑ e ∈ P.val, pathCost a b H w e) + s*runs P.val)
    ⟨0,Set.forall_mem_range.mpr fun P => pathObjective_nonneg hs hb hH w P.2⟩ ⟨B,h⟩

theorem pathValue_le_grid (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) (hm : 0 < m)
    (w : ℝ → ℝ) : pathValue s a b H w ≤ pathGrid s a b H m w := by
  obtain ⟨B,h,hB⟩ := grid_embed (pathCost a b H w) hs hm
  exact (pathValue_le hs hb hH w h).trans hB

theorem pathGrid_nonneg (hs : 0 ≤ s) (hb : 0 ≤ b) (hH : 0 ≤ H) (hm : 0 < m)
    (w : ℝ → ℝ) : 0 ≤ pathGrid s a b H m w :=
  (pathValue_nonneg hs hb hH w).trans (pathValue_le_grid hs hb hH hm w)

theorem pathGrid_le_one (s a b H : ℝ) (hm : 0 < m) (w : ℝ → ℝ) :
    pathGrid s a b H m w ≤ pathCost a b H w (0,1) + s := by
  let c := fun i j : ℕ => pathCost a b H w ((i:ℝ)/m,(j:ℝ)/m)
  have h := opt_le (fun i j => runEdge c i j + s) hm
  rw [opt_zero,zero_add] at h
  refine h.trans (add_le_add (le_trans (runEdge_le c hm one_pos (by simp)) ?_) le_rfl)
  simp [stretch,c,hm.ne']

end OracleCount.PseudoRegular
