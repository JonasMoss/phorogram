module

public import Information.DuoLimit
public import Information.Assembly
public import Information.Design
import Mathlib.Tactic

@[expose] public section

/-! # A finite menu with one bit per block

Each block of length T has its own fixed number of bins and offers two partitions, the grid
and the grid shifted by half a bin. The menu has at most 2 ^ blocks members. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk GeneralPilot
variable {f g : ℝ → ℝ} {n N M T J : ℕ}

/-- A chain of cells with endpoints e 0 < ... < e j on the mesh is a partition. -/
theorem chain_patch (f : ℝ → ℝ) (n : ℕ) (hN : 0 < N) (hM : 0 < M) (J : ℕ) (e : ℕ → ℕ) (j : ℕ)
    (h : ∀ i < j, e i < e (i+1)) :
    ∃ C, Patch (fun _ => True) (node N M J (e 0)) (node N M J (e j)) C ∧ e 0 ≤ e j ∧
      ∀ X : Fin n → ℝ, n * lossOf f X C =
        ∑ i ∈ Finset.range j, blockCost f X N M J (e i) (e (i+1)) := by
  induction j with
  | zero => exact ⟨∅, patch_empty _, le_rfl, fun _ => by simp [lossOf]⟩
  | succ j ih =>
    obtain ⟨C,hC,h0,hc⟩ := ih fun i hi => h i (by omega)
    have hj := h j (by omega)
    have hlt := node_strict hN hM J hj
    have hs := Patch.singleton (allowed := fun _ => True) hlt trivial trivial
    refine ⟨_,hC.append hs (node_mono N M J h0) hlt.le,h0.trans hj.le,fun X => ?_⟩
    rw [hC.lossOf_append hs, mul_add, hc, Finset.sum_range_succ, lossOf, Finset.sum_singleton,
      blockCost]

theorem duo_menu (f : ℝ → ℝ) (n : ℕ) (hN : 0 < N) (J κ : ℕ) :
    ∃ L : Finset Bins,
      (∀ C ∈ L, Patch (fun _ => True) ((J:ℝ)/N) (((J:ℝ)+1)/N) C) ∧
      L.card ≤ 2 ∧
      ∀ X : Fin n → ℝ, ∃ C ∈ L, n * lossOf f X C = duo (blockCost f X N (2*(κ+1)) J) κ := by
  classical
  have hM : 0 < 2*(κ+1) := by omega
  obtain ⟨A,hA,-,ha⟩ := chain_patch f n hN hM J (fun i => 2*i) (κ+1) (fun i _ => by omega)
  obtain ⟨C,hC,-,hc⟩ := chain_patch f n hN hM J (fun i => min (2*i-1) (2*(κ+1))) (κ+2)
    (fun i _ => by omega)
  have ha' (X : Fin n → ℝ) : n * lossOf f X A = gridA (blockCost f X N (2*(κ+1)) J) κ := ha X
  have hc' (X : Fin n → ℝ) : n * lossOf f X C = gridC (blockCost f X N (2*(κ+1)) J) κ := by
    rw [hc, Finset.sum_range_succ, Finset.sum_range_succ', gridC]
    rw [add_comm (∑ i ∈ Finset.range κ, _)]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      congr 1 <;> omega
    · congr 1 <;> omega
  rw [mul_zero, node_first, node_end N J hM] at hA
  rw [show min (2*(κ+2)-1) (2*(κ+1)) = 2*(κ+1) by omega,
    show min (2*0-1) (2*(κ+1)) = 0 by omega, node_first, node_end N J hM] at hC
  refine ⟨{A,C},?_,Finset.card_le_two,fun X => ?_⟩
  · intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hA
    · rwa [Finset.mem_singleton.mp hB]
  · rcases min_choice (gridA (blockCost f X N (2*(κ+1)) J) κ)
      (gridC (blockCost f X N (2*(κ+1)) J) κ) with h | h
    · exact ⟨A, by simp, (ha' X).trans h.symm⟩
    · exact ⟨C, by simp, (hc' X).trans h.symm⟩

/-- One bit per block attains the sum of the block risks. -/
theorem duo_menuBound (hD : Dens f g) (hT : 0 < T) (hn : 0 < n) :
    menuBound f n (blocks T n * Real.log 2) (blockTotal T (duoBlock f T) n) := by
  have hN := blocks_pos hT hn
  choose κ hκ using fun J => duoBlock_attained f hT n J
  let L (X : Fin n → ℝ) (J : ℕ) := duo (blockCost f X (blocks T n) (2*(κ J+1)) J) (κ J)
  obtain ⟨menu,hP,hcard,hX⟩ := concatenate (N := blocks T n) f n (fun J X => L X J)
    (fun _ => 2) (blocks T n) fun J _ => duo_menu f n hN J (κ J)
  have hN' : (blocks T n:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_self hN'] at hP
  have hi : ∀ J ∈ Finset.range (blocks T n), Integrable (fun X => L X J) (sampleLaw f n) :=
    fun J hJ => duo_int hD hn (Finset.mem_range.mp hJ) _
  have hne : 0 < menu.card := by
    obtain ⟨B,h,_⟩ := hX fun _ => 0
    exact Finset.card_pos.mpr ⟨B,h⟩
  refine ⟨menu, fun B hB => ⟨(hP B hB).proper,(hP B hB).knots,(hP B hB).sep,(hP B hB).covers⟩,
    ?_, fun X => (∑ J ∈ Finset.range (blocks T n), L X J) / widthScale n,
    (integrable_finsetSum _ hi).div_const _, ?_, ?_⟩
  · rw [← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast hne) ?_
    rw [Finset.prod_const, Finset.card_range] at hcard
    exact_mod_cast hcard
  · intro X
    obtain ⟨B,h,hsum⟩ := hX X
    refine ⟨B,h,le_of_eq ?_⟩
    dsimp only
    rw [← hsum, eq_div_iff (show widthScale n ≠ 0 by unfold widthScale; positivity)]
    rw [mul_right_comm,← pow_succ,scale_cube]
  · rw [integral_div,integral_finsetSum _ hi]
    refine le_of_eq ?_
    unfold blockTotal
    congr 1
    exact Finset.sum_congr rfl fun J _ => (hκ J).symm

end OracleCount.Information
