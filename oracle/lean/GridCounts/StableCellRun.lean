module
public import GridCounts.StableCellSpread
public import GridCounts.StableCellBad
public import GridCounts.StableCellCross
public import GridCounts.StableReverseThin
import Mathlib.Tactic

/-! # Runs of short bins inside ordinary cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the run crosses the next cell, it forces a chain of similar heights. Otherwise, there is room in the two cells for only a limited number of bins of appreciable width.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def shortRuns (b : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).filter fun i => i+1+M ≤ j ∧
    ∀ v, i+1 ≤ v → v < i+1+M → x (v+1)-x v ≤ b

variable {u a D r b s l c : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j n P C M m i : ℕ}

private theorem Route.cell_slope_count (hx : Route (latticeSites 0 u) 0 l x j)
    (hD : 0 < D) (hs : 0 < s) (hC : D ≤ C*s)
    (hc : 0 < c) (hc' : c*(n*D) ≤ √D)
    (hv : ∀ i ≤ j, ∀ k ≤ j, |W (x i)-W (x k)| ≤ c*|x i-x k|)
    (ho : ¬ cellNoise u a D r n W) (hd : ¬ cellDense a D ((2*r+1)*√D) n P W)
    (I : Finset ℕ) (hi : ∀ i ∈ I, i < j ∧ s ≤ x (i+1)-x i ∧
      a ≤ x (i+1) ∧ x (i+1) < a+n*D) : I.card ≤ C*P := by
  refine hx.cell_spread hD hs hC ho hd I hi ?_
  intro i h₁ k h₂
  refine (hv _ (hi i h₁).1 _ (hi k h₂).1).trans
    ((mul_le_mul_of_nonneg_left ?_ hc.le).trans hc')
  apply abs_le.mpr
  constructor <;> linarith only [(hi i h₁).2.2,(hi k h₂).2.2]

theorem Route.cell_thin (hx : Route (latticeSites 0 u) 0 l x j)
    (hD : 0 < D) (hs : 0 < s) (hC : D ≤ C*s) (hb : D ≤ b)
    (hL : n*D = m*(65537*b)) (hc : 0 < c) (hc' : c*(n*D) ≤ √D)
    (hv : ∀ i ≤ j, ∀ k ≤ j, |W (x i)-W (x k)| ≤ c*|x i-x k|)
    (hM : 4*C*P ≤ M) (hi : i ∈ shortRuns b M x j)
    {v : ℕ} (ht : v*(n*D) ≤ x (i+1) ∧ x (i+1) < v*(n*D)+n*D)
    (hgood : ¬ cellBad u D r b n P m W v)
    {T : Finset ℕ} (hT : ∀ i < j, i ∉ T → s ≤ x (i+1)-x i) :
    M ≤ 2*((Finset.Icc i (i+M) ∩ T).card) := by
  let L := n*D
  let a := v*L
  change a ≤ x (i+1) ∧ x (i+1) < a+L at ht
  obtain ⟨_,hk,hw⟩ := mem_filter.mp hi
  simp only [cellBad,not_or] at hgood
  obtain ⟨ho,hd,ho',hd',he⟩ := hgood
  have hr : x (i+1+M) < a+L+L := by
    refine lt_of_not_ge fun h => he (hx.cell_cross (hD.trans_le hb) hc ?_ hv
      (Nat.le_add_right _ _) hk ht.2.le ?_ hw)
    · rw [← hL]
      exact hc'.trans (sqrt_le_sqrt hb)
    rw [← hL]
    exact h

  let I := Finset.Icc i (i+M)
  let S := I \ T
  have hS (k) (h : k ∈ S) : k < j ∧ s ≤ x (k+1)-x k ∧
      a ≤ x (k+1) ∧ x (k+1) < a+L+L := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    have hkj : k < j := by omega
    exact ⟨hkj,hT k hkj h',ht.1.trans
      (hx.mono.monotoneOn (show i+1 ≤ j by omega) (show k+1 ≤ j from hkj) (Nat.succ_le_succ hl)),
      (hx.mono.monotoneOn hkj hk (by omega)).trans_lt hr⟩
  have hcard : S.card ≤ C*P+C*P := by
    rw [← card_filter_add_card_filter_not (s := S) (fun k => x (k+1) < a+L)]
    apply Nat.add_le_add
    · refine hx.cell_slope_count hD hs hC hc hc' hv ho hd _ ?_
      intro k h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact ⟨(hS k h).1,(hS k h).2.1,(hS k h).2.2.1,h'⟩
    refine hx.cell_slope_count hD hs hC hc hc' hv ho' hd' _ ?_
    intro k h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨(hS k h).1,(hS k h).2.1,le_of_not_gt h',(hS k h).2.2.2⟩
  have hsum : S.card + (I ∩ T).card = M+1 := by
    rw [show S = I \ T from rfl,card_sdiff_add_card_inter]
    unfold I
    rw [Nat.card_Icc]
    omega
  rw [mul_assoc] at hM
  change M ≤ 2*(I ∩ T).card
  omega

end OracleCount.GridCone
