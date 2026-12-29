module
public import GridCounts.StableOpenCount
import Mathlib.Tactic

/-! # The reverse count of crossing bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A long rival bin may contain many reference bins. Reserve its two
ends and the two sites one spacing inside. Each remaining crossing
costs an amount proportional to the full length of the rival bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r s γ : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem openCross.symm {a b u v : ℝ} (hc : openCross W a b u v) : openCross W u v a b := by
  rcases hc with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  exact Or.inr (Or.inr (Or.inl h))

def crossingEnds (s : ℝ) (y : ℕ → ℝ) (J : Finset ℕ) :=
  J.image y ∪ J.image (fun i => y (i+1)) ∪ J.image (fun i => y i+s) ∪
    J.image (fun i => y (i+1)-s)

theorem crossingEnds_le (s : ℝ) (y : ℕ → ℝ) (J : Finset ℕ) :
    (crossingEnds s y J).card ≤ 4*J.card := by
  unfold crossingEnds
  rw [show 4*J.card = J.card + J.card + J.card + J.card by omega]
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    card_image_le)) card_image_le)

theorem openCross.inner {a b : ℝ} {J : Finset ℕ} {n : ℕ}
    (hc : openCross W (y n) (y (n+1)) a b) (hn : n ∈ J) (hw : s ≤ b-a)
    (h : ∀ z ∈ crossingEnds s y J, a ≤ z → z ≤ b → False) :
    nestedCross W s (y n) a b (y (n+1)) := by
  have h₁ := h (y n) (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_image.mpr ⟨n,hn,rfl⟩))))
  have h₂ := h (y (n+1)) (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨n,hn,rfl⟩))))
  rcases hc with ⟨h₃,h₄,h₅,_⟩|⟨h₃,h₄,_,_⟩|⟨h₃,_,h₄,hc⟩|⟨h₃,h₄,h₅,_⟩
  · exact (h₂ h₄.le h₅.le).elim
  · exact (h₁ h₃.le h₄.le).elim
  · refine ⟨?_,hw,?_,hc⟩
    · by_contra! hlt
      exact h (y n+s) (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨n,hn,rfl⟩)))
        (by linarith) (by linarith)
    · by_contra! hlt
      exact h (y (n+1)-s) (mem_union_right _ (mem_image.mpr ⟨n,hn,rfl⟩))
        (by linarith) (by linarith)
  exact (h₁ h₃.le (h₄.trans h₅).le).elim

theorem turnNear.crossing_reverse (hy : turnNear S l r γ W y m) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hf : (S ∩ Set.Icc l r).Finite)
    (hs : 0 < s) (d : ℝ) :
    ((crossingBins W y m x j).card:ℝ) ≤ 1 + (deleteExceptions W s d x j).card +
      8*((crossingBins W x j y m).card:ℝ) + 4*γ/s^3 := by
  let J := crossingBins W x j y m
  let H := hitBins (crossingEnds s y J) x j
  let A := deleteExceptions W s d x j
  let M := insert (j-1) A ∪ H
  let I := crossingBins W y m x j \ M
  let F := fee W id 0
  have hl : l ∈ S := hx.left ▸ hx.mem 0 (Nat.zero_le _)
  have he (n : ℕ) (hn : n < m) := edgeExcess_nonneg hf hl
    (hy.1.site hn.le) (hy.1.site hn) (hy.1.inc n hn) F
  have hc : (I.card:ℝ)*s*(s^2/4) ≤ γ := by
    refine (hx.height_charge hy.1 I (fun n => edgeExcess S l F (y n) (y (n+1)))
      (by positivity) he ?_).trans ?_
    swap
    · rw [hy.1.edgeExcess_sum F]
      exact sub_le_iff_le_add'.mpr hy.2
    intro i hi
    obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
    obtain ⟨hi,n,hn,hcross⟩ := mem_filter.mp hi
    have hij := mem_range.mp hi
    have hn' : n ∈ J := mem_filter.mpr ⟨mem_range.mpr hn,i,hij,hcross.symm⟩
    have hi' : i ≠ j-1 := by
      rintro rfl
      exact hout (mem_union_left _ (mem_insert_self _ _))
    have hw : s ≤ x (i+1)-x i := by
      by_contra! hlt
      exact hout (mem_union_left _ (mem_insert_of_mem (show i ∈ A from
        mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl hlt.le⟩)))
    have hnested := hcross.inner hn' hw (fun z hz ha hb =>
      hout (mem_union_right _ (mem_filter.mpr ⟨hi,z,hz,ha,hb⟩)))
    have hgain := hnested.excess_length hs hf hl (hy.1.site hn.le) (hx.site hij.le)
      (hx.site hij) (hy.1.site hn)
    rw [hx.edgeExcess_zero hf hb hij,add_zero] at hgain
    refine ⟨by omega,hw,n,hn,?_,?_,hgain⟩
    · linarith only [hnested.1,hx.inc i hij]
    · linarith only [hnested.2.2.1,hs]
  have hi : (I.card:ℝ) ≤ 4*γ/s^3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hc]
  have hH : H.card ≤ 8 * J.card :=
    (hx.hitBins_le _).trans ((Nat.mul_le_mul_left 2 (crossingEnds_le _ _ _)).trans_eq (by omega))
  have hm : (crossingBins W y m x j).card ≤ 1 + A.card + 8*J.card + I.card := by
    have hu : crossingBins W y m x j ⊆ M ∪ I := by
      intro i hi
      by_cases h : i ∈ M
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
    have hm : M.card ≤ 1 + A.card + 8*J.card :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_insert_le _ _).trans_eq (by omega)) hH)
    exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add hm le_rfl))
  exact ((Nat.cast_le (α:=ℝ)).mpr hm).trans (by push_cast; exact add_le_add le_rfl hi)

end OracleCount.GridCone
