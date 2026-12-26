module

public import PseudoRegular.RunCell
public import PseudoRegular.Measurable
public import SharpRisk.Joining
import Mathlib.Tactic

/-! The sample loss with a start price. Pasting a run or block can only
decrease the sum of the separate run counts. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {n N m : ℕ} {f g : ℝ → ℝ} {t : ℝ}

local instance : Nonempty {B : Bins // FreePartition B} := by
  obtain ⟨B,hB,_⟩ := feasible one_pos
  exact ⟨B,hB⟩

theorem runPriced_bdd (f : ℝ → ℝ) (ht : 0 ≤ t) (X : Fin n → ℝ) :
    BddBelow (range fun B : {B : Bins // FreePartition B} =>
      (n * histLoss f X B + t * runs B.1)) :=
  ⟨0, forall_mem_range.2 fun B => by have := histLoss_nonneg f X B.1; positivity⟩

theorem runPricedLoss_le (f : ℝ → ℝ) (ht : 0 ≤ t) (X : Fin n → ℝ) {B : Bins}
    (hB : FreePartition B) : runPricedLoss f t X ≤ n * histLoss f X B + t * runs B :=
  ciInf_le (runPriced_bdd f ht X) ⟨B, hB⟩

theorem runPricedLoss_nonneg (f : ℝ → ℝ) (ht : 0 ≤ t) (X : Fin n → ℝ) : 0 ≤ runPricedLoss f t X :=
  le_ciInf fun B => by have := histLoss_nonneg f X B.1; positivity

/-- Some partition comes close to the infimum. -/
theorem runPricedLoss_near (f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, FreePartition B ∧ n * histLoss f X B + t * runs B ≤ runPricedLoss f t X + ε := by
  obtain ⟨B, h⟩ := exists_lt_of_ciInf_lt (show runPricedLoss f t X < runPricedLoss f t X + ε by linarith)
  exact ⟨B.1, B.2, h.le⟩

theorem runPricedLoss_ext (f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) :
    runPricedLoss (ext f) t X = runPricedLoss f t X := by
  simp only [runPricedLoss, histLoss_ext]

theorem runPriced_measurable (hf : Continuous f) (ht : 0 ≤ t) :
    Measurable (runPricedLoss (n := n) f t) :=
  measurable_runPricedLoss (g := fun _ : Fin n → ℝ => f)
    (hf.measurable.comp measurable_snd) (fun _ => hf) ht

theorem stretch_patch (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m)
    (J i : ℕ) {w : ℕ} (hw : 0 < w) (q : ℕ) :
    ∃ C, Patch (fun _ => True) (node N m J i) (node N m J (i+q*w)) C ∧
      runStarts C ⊆ {(node N m J i,node N m J (i+w))} ∧
      n * lossOf f X C = stretch (blockCost f X N m J) i w q ∧
      (0 < q → prev (node N m J (i+q*w),node N m J (i+(q+1)*w)) ∈ C) := by
  induction q with
  | zero => exact ⟨∅,by simpa using patch_empty (node N m J i),by simp [runStarts],
      by simp [lossOf,stretch],by simp⟩
  | succ q ih =>
    obtain ⟨C,hC,hr,hl,hprev⟩ := ih
    let e := (node N m J (i+q*w), node N m J (i+(q+1)*w))
    have hlt := node_strict hN hm J (show i+q*w < i+(q+1)*w by rw [Nat.add_mul]; omega)
    have hs := Patch.singleton (allowed := fun _ => True) hlt trivial trivial
    refine ⟨C ∪ {e},hC.append hs (node_mono _ _ _ (Nat.le_add_right _ _)) hlt.le,?_,?_,?_⟩
    · intro u hu
      obtain ⟨h1,h2⟩ := mem_runStarts.mp hu
      rcases Finset.mem_union.mp h1 with h | h
      · exact hr (mem_runStarts.mpr ⟨h,fun hp => h2 (Finset.mem_union_left _ hp)⟩)
      rw [Finset.mem_singleton.mp h] at h2 ⊢
      rcases Nat.eq_zero_or_pos q with hq | hq
      · simp [e,hq]
      exact False.elim (h2 (Finset.mem_union_left _ (hprev hq)))
    · unfold e
      rw [hC.lossOf_append hs,mul_add,hl,stretch,stretch,Finset.sum_range_succ]
      simp [lossOf,blockCost]
    · intro _
      apply Finset.mem_union_right
      rw [Finset.mem_singleton]
      unfold e prev node
      push_cast
      congr 1; ring

theorem opt_patchU (ht : 0 ≤ t) (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (J j : ℕ) :
    ∃ C, Patch (fun _ => True) (node N m J 0) (node N m J j) C ∧ n * lossOf f X C + t * runs C ≤
      SharpRisk.opt (fun i j => runEdge (blockCost f X N m J) i j + t) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨∅, patch_empty _, by simp [lossOf, opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => runEdge (blockCost f X N m J) i j + t) hj
      obtain ⟨C, hC, hl⟩ := ih i hi
      obtain ⟨w,q,hw,_,heq,he'⟩ := runEdge_eq (blockCost f X N m J) hi
      obtain ⟨A,hA,hr,hcost,_⟩ := stretch_patch f X hN hm J i hw q
      rw [heq] at hA
      refine ⟨_, hC.append hA (node_mono N m J (Nat.zero_le i)) (node_mono N m J hi.le), ?_⟩
      have hcount : runs (C ∪ A) ≤ runs C + 1 := (runs_union_le C A).trans
        (Nat.add_le_add_left ((Finset.card_le_card hr).trans (Finset.card_singleton _).le) _)
      have h1 : (runs (C ∪ A):ℝ) ≤ runs C + 1 := by exact_mod_cast hcount
      rw [hC.lossOf_append hA, mul_add, he, he',hcost]
      linarith only [hl,mul_le_mul_of_nonneg_left h1 ht]

/-- The first J blocks together. -/
theorem blocks_patchU (ht : 0 ≤ t) (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m)
    (J : ℕ) : ∃ C, Patch (fun _ => True) 0 ((J:ℝ)/N) C ∧
      n * lossOf f X C + t * runs C ≤ ∑ i ∈ Finset.range J, blockU t f X N m i := by
  classical
  induction J with
  | zero => exact ⟨∅, by simpa using patch_empty 0, by simp [lossOf]⟩
  | succ J ih =>
    obtain ⟨C, hC, hl⟩ := ih
    obtain ⟨C', hC', hl'⟩ := opt_patchU ht f X hN hm J m
    rw [node_first, node_end N J hm] at hC'
    have h1 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    refine ⟨C ∪ C', by push_cast; exact hC.append hC' (by positivity) h1, ?_⟩
    have hc : (runs (C ∪ C') : ℝ) ≤ runs C + runs C' := by
      exact_mod_cast runs_union_le _ _
    have h2 := mul_le_mul_of_nonneg_left hc ht
    rw [hC.lossOf_append hC', mul_add, Finset.sum_range_succ, blockU]
    linarith

theorem runPriced_le_blocks (ht : 0 ≤ t) (hD : Dens f g) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) :
    runPricedLoss f t X ≤ ∑ J ∈ Finset.range N, blockU t f X N m J := by
  obtain ⟨C, hC, hl⟩ := blocks_patchU ht f X hN hm N
  rw [div_self (by positivity : (N:ℝ) ≠ 0)] at hC
  have hP : FreePartition C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← hP.histLoss_cont X hD.cont] at hl
  exact (runPricedLoss_le f ht X hP).trans hl

theorem integrable_runPriced (ht : 0 ≤ t) (hD : Dens f g) (hn : 0 < n) :
    Integrable (runPricedLoss (n := n) f t) (iidLaw (densLaw f) n) := by
  refine (integrable_blockU ht hD hn one_pos (N := 1) one_pos).mono'
    (runPriced_measurable hD.cont ht).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (runPricedLoss_nonneg f ht X)]
  simpa using runPriced_le_blocks ht hD X one_pos one_pos

end OracleCount.PseudoRegular
