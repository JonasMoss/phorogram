module
public import Penalised.Glue
public import Penalised.GlueGrid
public import Penalised.GlueDistance
public import Penalised.GlueIntegral
import Mathlib.Tactic

/-! Realised loss on all complete blocks of a patch. The remaining strip is
excluded, including when the patch has no complete blocks. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem grid_blockISE {n J : ℕ} {a b w : ℝ} {D : Bins} {f : ℝ → ℝ} {Z : Finset ℝ}
    {l : Fin (gridCount a b w J) → List Bin} (X : Fin n → ℝ) (hf : H1Density f)
    (hw : 0<w) (hj : 0<J) (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (h : CutFamily w J (patchGrid a b w J) Z) (hd : Valid w D) (hz : HasCuts Z D)
    (hl : Restricts D (patchGrid a b w J) w J l) :
    blockISE f X (patchGrid a b w J) w l =
      ∫ t in a..(gridStart a w J (gridCount a b w J)), (f t - histogram X D t)^2 := by
  let g := gridStart a w J
  let L := fun t => (f t - histogram X D t)^2
  have hs (i : ℕ) : g (i+1) = g i + w*J := by simp [g,gridStart,add_mul,add_assoc]
  have hi (i : ℕ) (hi : i < gridCount a b w J) : IntervalIntegrable L volume (g i) (g (i+1)) := by
    obtain ⟨hu,hv⟩ := patchGrid_bounds hab hw hj ⟨i,hi⟩
    rw [hs]
    refine (glue_patch_int hf hd.1 X).mono_set ?_
    rw [uIcc_of_le zero_le_one,uIcc_of_le (le_add_of_nonneg_right (by positivity : 0 ≤ w*J))]
    exact Icc_subset_Icc (ha.trans hu) (hv.trans hb)
  calc
    _ = ∑ i : Fin (gridCount a b w J), ∫ t in g i.val..g (i.val+1), L t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : HasCuts {patchGrid a b w J i,patchGrid a b w J i+w*J} D := by
        intro z hz'
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · exact hz _ (h.endpoints i).1
        · exact hz _ (h.endpoints i).2
      rw [hs]
      exact ((hl i).2 (fun e => binLossOf f X e.1 e.2)).trans
        (block_integral X hd hc (h.left i) (h.right i) hw hf)
    _ = ∑ i ∈ Finset.range (gridCount a b w J), ∫ t in g i..g (i+1), L t :=
      Fin.sum_univ_eq_sum_range (fun i => ∫ t in g i..g (i+1), L t) _
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals hi,show g 0 = a by simp [g,gridStart]]

end OracleCount.Penalised.Local
