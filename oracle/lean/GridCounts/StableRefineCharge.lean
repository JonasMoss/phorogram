module
public import GridCounts.StableRefine
import Mathlib.Tactic

/-! # Charging new knots outside the split shell

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Each well-separated new knot outside the shell set pays a positive
amount on its following edge in the surplus bound for that segment.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r s D η : ℝ} {x y : ℕ → ℝ} {j m i t : ℕ}
  {N : Finset ℝ} {W : ℝ → ℝ}

theorem BestPath.splitSurplus_nonneg (hb : BestPath S (fee W id 0) x j)
    (ht : t < j) {p : ℝ} (hp : p ∈ S) (hl : x t ≤ p) (hr : p ≤ x (t+1)) :
    0 ≤ splitSurplus W (x t) (x (t+1)) p := by
  rcases hl.eq_or_lt with rfl|ha
  · simp [splitSurplus,splitRadius]
  rcases hr.eq_or_lt with rfl|hd
  · simp [splitSurplus,splitRadius]
  exact sub_nonneg.mpr (hb.split_exterior ht hp ha hd)

def refineCharge (s D η : ℝ) (N : Finset ℝ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m i : ℕ) :=
  if i ∈ refinedSites s D x j y m ∧ y i ∉ N then η*s^3/2 else 0

private theorem refineCharge_le (hx : Route S l r x j) (hb : BestPath S (fee W id 0) x j)
    (hy : Route S l r y m) (hs' : 0 < s) (hη : 0 < η)
    (hN : ∀ p ∈ S ∩ Ioo l r, ∀ i < j, splitBand W p D η (x i) (x (i+1)) → p ∈ N)
    (ht : t < j) (hi : i < m) (hl : x t ≤ y i) (hr : y (i+1) ≤ x (t+1)) :
    refineCharge s D η N x j y m i ≤
      (y (i+1)-y i)*(splitSurplus W (x t) (x (t+1)) (y i) +
        splitSurplus W (x t) (x (t+1)) (y (i+1))) +
      (splitSurplus W (x t) (x (t+1)) (y (i+1)) -
        splitSurplus W (x t) (x (t+1)) (y i))^2/(y (i+1)-y i) := by
  have hinc := hy.inc _ hi
  have hw := sub_pos.mpr hinc
  have h₁ := hb.splitSurplus_nonneg ht (hy.mem i hi.le) hl (hinc.le.trans hr)
  have h₂ := hb.splitSurplus_nonneg ht (hy.mem _ hi) (hl.trans hinc.le) hr
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂) hw.le)
  unfold refineCharge
  split
  · rename_i h
    obtain ⟨_,hw',a,ha,_,_,hal,har,hd,hD⟩ := mem_refinedSites.mp h.1
    have he := hx.refine_unique ht ha hl (hinc.trans_le hr) hal.le har
    subst a
    have hp : y i ∈ S ∩ Ioo l r := ⟨hy.mem i hi.le,(hx.site ht.le).2.1.trans_lt hal,
      har.trans_le (hx.site ht).2.2⟩
    have hout : (1+η)*splitRadius (y i) (x t) (x (t+1)) <
        |W (y i) - splitChord W (y i) (x t) (x (t+1))| := by
      by_contra! he
      exact h.2 (hN _ hp t ht ⟨hal,har,hD,hb.split_exterior ht hp.1 hal har,he⟩)
    have hgap : η*(s^2/2) ≤ splitSurplus W (x t) (x (t+1)) (y i) := by
      unfold splitSurplus
      linarith only [hout,mul_le_mul_of_nonneg_left hd hη.le]
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul hw' hgap (by positivity) hw.le)
  · exact mul_nonneg hw.le h₁

theorem refineCharge_segment (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m) (hs' : 0 < s) (hη : 0 < η)
    (hN : ∀ p ∈ S ∩ Ioo l r, ∀ i < j, splitBand W p D η (x i) (x (i+1)) → p ∈ N)
    (ht : t < j) :
    (∑ i ∈ refineInterval (x t) (x (t+1)) y m, refineCharge s D η N x j y m i) ≤
      ∑ i ∈ refineInterval (x t) (x (t+1)) y m, edgeExcess S l (fee W id 0) (y i) (y (i+1)) := by
  rcases (refineInterval (x t) (x (t+1)) y m).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,hi⟩ := h
  obtain ⟨_,⟨a,ha,ha'⟩,⟨b,hb',hb''⟩,_⟩ := Finset.mem_filter.mp hi
  have hab : a ≤ b := by
    by_contra! h
    have h' := hy.mono hb' ha h
    rw [ha',hb''] at h'
    exact (hx.inc _ ht).not_ge h'.le
  have he := hy.refineInterval_eq ha hb'
  rw [ha',hb''] at he
  rw [he,refine_excess hs hx hb ht hab ha' hb'']
  have hi' (k) (hk : k ∈ Finset.Ico a b) := hy.inc k ((Finset.mem_Ico.mp hk).2.trans_le hb')
  refine le_trans ?_ (splitSurplus_path hab W hi' ha' hb'' (hx.inc _ ht))
  refine Finset.sum_le_sum ?_
  intro k hk
  obtain ⟨hak,hkb⟩ := Finset.mem_Ico.mp hk
  have hk' := hkb.trans_le hb'
  refine refineCharge_le hx hb hy hs' hη hN ht hk' ?_ ?_
  · rw [← ha']
    exact hy.mono.monotoneOn ha hk'.le hak
  · rw [← hb'']
    exact hy.mono.monotoneOn (show k+1 ≤ m from hk') hb' hkb

end OracleCount.GridCone
