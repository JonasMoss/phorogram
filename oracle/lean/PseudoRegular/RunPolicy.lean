module

public import PseudoRegular.RunUpper
public import PseudoRegular.RunTwoSide
import Mathlib.Tactic

/-! An optimal grid policy at one price gives an affine upper bound at every
other price. Its paid transition count can exceed the number of actual runs
when adjacent stretches have the same width. -/
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {n N m : ℕ} {f : ℝ → ℝ} {t : ℝ}

private theorem opt_policy (t : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N)
    (hm : 0 < m) (J j : ℕ) :
    ∃ C R, Patch (fun _ => True) (node N m J 0) (node N m J j) C ∧ (runs C:ℝ) ≤ R ∧
      n * lossOf f X C + t * R = opt (fun i j => runEdge (blockCost f X N m J) i j + t) j ∧
      ∀ s : ℝ, opt (fun i j => runEdge (blockCost f X N m J) i j + s) j ≤
        n * lossOf f X C + s * R := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨∅,0,patch_empty _,by simp,by simp [lossOf,opt_zero],by simp [lossOf,opt_zero]⟩
    obtain ⟨i,hi,he⟩ := opt_eq (fun i j => runEdge (blockCost f X N m J) i j + t) hj
    obtain ⟨C,R,hC,hR,hl,hs⟩ := ih i hi
    obtain ⟨w,q,hw,_,heq,hedge⟩ := runEdge_eq (blockCost f X N m J) hi
    obtain ⟨A,hA,hr,hcost,_⟩ := stretch_patch f X hN hm J i hw q
    rw [heq] at hA
    refine ⟨C ∪ A,R+1,hC.append hA (node_mono N m J (Nat.zero_le i))
      (node_mono N m J hi.le),?_,?_,?_⟩
    · have hcount : runs (C ∪ A) ≤ runs C + 1 := (runs_union_le C A).trans
        (Nat.add_le_add_left ((Finset.card_le_card hr).trans (Finset.card_singleton _).le) _)
      have h1 : (runs (C ∪ A):ℝ) ≤ runs C + 1 := by exact_mod_cast hcount
      linarith
    · rw [hC.lossOf_append hA,mul_add,he,hedge,hcost,← hl]
      ring
    · intro s
      refine (opt_le _ hi).trans ?_
      rw [hC.lossOf_append hA,mul_add,hedge,hcost]
      linarith only [hs s]

private theorem blocks_policy (t : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N)
    (hm : 0 < m) (J : ℕ) :
    ∃ C R, Patch (fun _ => True) 0 ((J:ℝ)/N) C ∧ (runs C:ℝ) ≤ R ∧
      n * lossOf f X C + t * R = ∑ i ∈ Finset.range J, blockU t f X N m i ∧
      ∀ s : ℝ, ∑ i ∈ Finset.range J, blockU s f X N m i ≤ n * lossOf f X C + s * R := by
  induction J with
  | zero => exact ⟨∅,0,by simpa using patch_empty 0,by simp,by simp [lossOf],by simp [lossOf]⟩
  | succ J ih =>
    obtain ⟨C,R,hC,hR,hl,hs⟩ := ih
    obtain ⟨A,U,hA,hU,hl',hs'⟩ := opt_policy t f X hN hm J m
    rw [node_first,node_end N J hm] at hA
    have h1 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    refine ⟨C ∪ A,R+U,by push_cast; exact hC.append hA (by positivity) h1,?_,?_,?_⟩
    · have hc : (runs (C ∪ A) : ℝ) ≤ runs C + runs A := by exact_mod_cast runs_union_le _ _
      exact hc.trans (add_le_add hR hU)
    · rw [hC.lossOf_append hA,mul_add,Finset.sum_range_succ,blockU,← hl,← hl']
      ring
    · intro s
      rw [hC.lossOf_append hA,mul_add,Finset.sum_range_succ,blockU]
      linarith only [hs s,hs' s]

theorem grid_policy (h : H1Density f) {q n : ℕ} (hq : 0 < q) (hn : 0 < n)
    {t : ℝ} (_ht : 0 ≤ t) (X : Fin n → ℝ) :
    ∃ B R, FreePartition B ∧ (runs B:ℝ) ≤ R ∧ n * histLoss f X B + t * R ≤ gridSum f q t X ∧
      ∀ s : ℝ, gridSum f q s X ≤ n * histLoss f X B + s * R := by
  have hb := blocks_pos hq hn
  obtain ⟨C,R,hC,hR,hl,hs⟩ := blocks_policy t (ext f) X hb (Nat.mul_pos hq hq) (blocks q n)
  rw [div_self (by positivity : (blocks q n:ℝ) ≠ 0)] at hC
  have hP : FreePartition C := ⟨hC.proper,hC.knots,hC.sep,hC.covers⟩
  rw [← hP.histLoss_cont X h.dens.cont,histLoss_ext] at hl hs
  exact ⟨C,R,hP,hR,hl.le,hs⟩

end OracleCount.PseudoRegular
