module

public import PseudoRegular.StageB
public import PseudoRegular.Chains
public import HaarRisk.Tree
public import BorelCounts.Enumerate
import Mathlib.Tactic

/-! The local choice at critical budgets. Removing the midpoint of two
equal bins can create at most two new runs. Savings add pathwise. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk HaarRisk

variable {B : Bins} {l t r : ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem runs_merge_le (B : Bins) (he : t-l = r-t) :
    runs (mergeBin B l t r) ≤ runs B + 2 := by
  have hs : runStarts ((B.erase (l,t)).erase (t,r)) ⊆ runStarts (B.erase (t,r)) := by
    intro e hx
    obtain ⟨hx,hy⟩ := mem_runStarts.mp hx
    simp only [Finset.mem_erase] at hx hy
    refine mem_runStarts.mpr ⟨Finset.mem_erase.mpr ⟨hx.1,hx.2.2⟩,fun hp => ?_⟩
    obtain ⟨hp,hp'⟩ := Finset.mem_erase.mp hp
    refine hy ⟨hp,?_,hp'⟩
    intro h
    apply hx.1
    simp only [prev,Prod.mk.injEq] at h
    exact Prod.ext h.2 (by linarith [h.1,h.2])
  exact (runs_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_le_card hs).trans (runs_erase_le B (t,r))))

def mergeGain (f : ℝ → ℝ) (X : Fin n → ℝ) (l t r : ℝ) :=
  noiseEnergy (ext f) X l t r - trueEnergy (ext f) n l t r

theorem mergeGain_eq (h : H1Density f) (X : Fin n → ℝ) (hl : l < t) (hr : t < r)
    (he : t-l = r-t) :
    mergeGain f X l t r = n * ((massErr (ext f) X l t - massErr (ext f) X t r)^2 -
      ((prim (ext f) t - prim (ext f) l) - (prim (ext f) r - prim (ext f) t))^2) / (r-l) := by
  rw [mergeGain,noiseEnergy_eq _ _ hl hr,trueEnergy_eq h.dens.cont n hl hr,he]
  have := sub_pos.mpr hr
  have := sub_pos.mpr (hl.trans hr)
  field_simp

theorem merge_loss_identity (h : H1Density f) (X : Fin n → ℝ) (hb : FreePartition B)
    (hl : (l,t) ∈ B) (hr : (t,r) ∈ B) :
    n * histLoss f X (mergeBin B l t r) + mergeGain f X l t r = n * histLoss f X B := by
  have h1 : l < t := (hb.proper _ hl).2.1
  have h2 : t < r := (hb.proper _ hr).2.1
  have hs := hb.merge_sum hl hr (fun e => binLossOf (ext f) X e.1 e.2)
  change lossOf (ext f) X (mergeBin B l t r) +
    (binLossOf (ext f) X l t + binLossOf (ext f) X t r) =
    lossOf (ext f) X B + binLossOf (ext f) X l r at hs
  rw [← (hb.merge hl hr).histLoss_cont _ h.dens.cont,← hb.histLoss_cont _ h.dens.cont,
    histLoss_ext,histLoss_ext,binLossOf_bias h.dens.cont X h1,
    binLossOf_bias h.dens.cont X h2,binLossOf_bias h.dens.cont X (h1.trans h2)] at hs
  unfold mergeGain noiseEnergy trueEnergy
  linarith only [congrArg (fun z : ℝ => (n:ℝ)*z) hs]


/-- A collection of pairs refers to the original partition. Distinct pairs may
touch at outer endpoints but may not share a bin. -/
structure BinPair where
  left : ℝ
  mid : ℝ
  right : ℝ

def BinPair.cells (p : BinPair) : Bins :=
  {(p.left,p.mid),(p.mid,p.right)}

def BinPair.saving (p : BinPair) (f : ℝ → ℝ) (X : Fin n → ℝ) :=
  max 0 (mergeGain f X p.left p.mid p.right)

theorem realize_savings (h : H1Density f) (X : Fin n → ℝ) (hb : FreePartition B)
    (P : Finset BinPair) (hp : ∀ p ∈ P, p.cells ⊆ B)
    (he : ∀ p ∈ P, p.mid-p.left = p.right-p.mid)
    (hd : (↑P : Set BinPair).PairwiseDisjoint BinPair.cells) :
    ∃ D, FreePartition D ∧ runs D ≤ runs B + 2*P.card ∧
      n * histLoss f X D + ∑ p ∈ P, p.saving f X = n * histLoss f X B := by
  classical
  induction P using Finset.induction_on generalizing B with
  | empty => exact ⟨B,hb,by simp,by simp⟩
  | @insert p P hnot ih =>
    have hi : ∀ q ∈ P, q ∈ insert p P := fun _ => Finset.mem_insert_of_mem
    have hi' : p ∈ insert p P := Finset.mem_insert_self _ _
    have hh : ∀ q ∈ P, q.mid-q.left = q.right-q.mid := fun q hq => he q (hi q hq)
    have dd : (↑P : Set BinPair).PairwiseDisjoint BinPair.cells :=
      fun i h1 j h2 hij => hd (hi _ h1) (hi _ h2) hij
    rw [Finset.sum_insert hnot,Finset.card_insert_of_notMem hnot]
    by_cases hg : 0 ≤ mergeGain f X p.left p.mid p.right
    · have h1 : (p.left,p.mid) ∈ B := hp p hi' (by simp [BinPair.cells])
      have h2 : (p.mid,p.right) ∈ B := hp p hi' (by simp [BinPair.cells])
      have hs (q) (hq : q ∈ P) : q.cells ⊆ mergeBin B p.left p.mid p.right := by
        intro e hx
        have hne : q ≠ p := by rintro rfl; contradiction
        have hn : e ∉ p.cells := Finset.disjoint_left.mp (hd (hi q hq) hi' hne) hx
        simp only [BinPair.cells,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn.2,
          Finset.mem_erase.mpr ⟨hn.1,hp q (hi q hq) hx⟩⟩)
      obtain ⟨D,hD,hc,hs'⟩ := ih (hb.merge h1 h2) hs hh dd
      refine ⟨D,hD,?_,?_⟩
      · have := runs_merge_le B (he p hi')
        omega
      · rw [BinPair.saving,max_eq_right hg]
        linarith only [hs',merge_loss_identity h X hb h1 h2]
    · obtain ⟨D,hD,hc,hs⟩ := ih hb (fun q hq => hp q (hi q hq)) hh dd
      refine ⟨D,hD,by omega,?_⟩
      rwa [BinPair.saving,max_eq_left (le_of_not_ge hg),zero_add]

theorem runLoss_pair_bound (h : H1Density f) (X : Fin n → ℝ) (hb : FreePartition B)
    (P : Finset BinPair) (hp : ∀ p ∈ P, p.cells ⊆ B)
    (he : ∀ p ∈ P, p.mid-p.left = p.right-p.mid)
    (hd : (↑P : Set BinPair).PairwiseDisjoint BinPair.cells)
    {k : ℕ} (hk : runs B + 2*P.card ≤ k) :
    n * runLoss f X k + ∑ p ∈ P, p.saving f X ≤ n * histLoss f X B := by
  obtain ⟨D,hD,hc,hs⟩ := realize_savings h X hb P hp he hd
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (runLoss_le f X hD (hc.trans hk))
    (Nat.cast_nonneg n)) _) hs.le


/-- A finite-sample certificate of improvement. The qualifying events need
only marginal probability bounds. Pair decisions may be dependent. -/
theorem expected_pair_bound (h : H1Density f) (hn : 0 < n) (hb : FreePartition B)
    (P : Finset BinPair) (hp : ∀ p ∈ P, p.cells ⊆ B)
    (he : ∀ p ∈ P, p.mid-p.left = p.right-p.mid)
    (hd : (↑P : Set BinPair).PairwiseDisjoint BinPair.cells)
    {k : ℕ} (hk : runs B + 2*P.card ≤ k) {D δ : ℝ}
    (hs : ∀ p ∈ P, trueEnergy (ext f) n p.left p.mid p.right ≤ D)
    (ht : ∀ p ∈ P, δ ≤ (sampleLaw f n).real
      {X | D+1 ≤ noiseEnergy (ext f) X p.left p.mid p.right}) :
    n * (∫ X, runLoss f X k ∂sampleLaw f n) + P.card * δ ≤ n * expected f n B := by
  have := h.prob
  let E (p : BinPair) := {X : Fin n → ℝ | D+1 ≤ noiseEnergy (ext f) X p.left p.mid p.right}
  let F (p : BinPair) := (E p).indicator (fun _ => (1:ℝ))
  have hm (p) : MeasurableSet (E p) := by
    have hmeas (u v : ℝ) : Measurable (fun X : Fin n → ℝ => massErr (ext f) X u v) :=
      (measurable_sampleMass n u v).sub_const _
    unfold E noiseEnergy
    apply measurableSet_le measurable_const
    fun_prop
  have hi (p) (_ : p ∈ P) : Integrable (F p) (sampleLaw f n) :=
    (integrable_const _).indicator (hm p)
  have hsum := integrable_finsetSum P hi
  have hk' : 0 < k := (runs_pos hb).trans_le ((Nat.le_add_right _ _).trans hk)
  have hpt (X : Fin n → ℝ) : n * runLoss f X k + ∑ p ∈ P, F p X ≤ n * histLoss f X B := by
    refine le_trans (add_le_add le_rfl (Finset.sum_le_sum ?_)) (runLoss_pair_bound h X hb P hp he hd hk)
    intro p hmem
    by_cases hx : X ∈ E p
    · unfold F; rw [indicator_of_mem hx,BinPair.saving]
      refine le_trans ?_ (le_max_right _ _)
      unfold mergeGain
      change D+1 ≤ _ at hx
      linarith [hs p hmem]
    · unfold F; rw [indicator_of_notMem hx]
      exact le_max_left _ _
  have hu := integral_mono (((runLoss_int h hn hk').const_mul (n:ℝ)).add hsum)
    ((hist_int h hn hb).const_mul (n:ℝ)) hpt
  rw [integral_add' ((runLoss_int h hn hk').const_mul _) hsum,integral_const_mul,
    integral_const_mul,integral_finsetSum _ hi] at hu
  refine le_trans (add_le_add le_rfl ?_) hu
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun p hmem => ?_
  unfold F; rw [integral_indicator_const _ (hm p),smul_eq_mul,mul_one]
  exact ht p hmem

end OracleCount.PseudoRegular
