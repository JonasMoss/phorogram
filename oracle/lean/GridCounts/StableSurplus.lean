module
public import GridCounts.StableCrossCost
public import GridCounts.StableParabola
import Mathlib.Tactic

/-! # Refining an edge of positive excess

For oracle/notes/ratio-one-general.md §8, zero-price stability.
A profitable split can save at most the reduced cost of the edge.
This pays for a negative surplus anywhere on the edge. Weighting
the absolute surplus by the widths of the refining bins charges
the coarse edge a bounded number of times.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r a b p : ℝ} {W : ℝ → ℝ}

private theorem split_saving {A X D : ℝ} (hA : 0 < A) (hX : 0 < X)
    (hD : |D| ≤ X/2) :
    -(A*(|D|-X/2))/2 ≤ -(A/X * (D^2-(X/2)^2)) := by
  have h := mul_nonneg (abs_nonneg D) (sub_nonneg.mpr hD)
  rw [← sq_abs D]
  field_simp
  linarith only [h]

theorem splitSurplus_abs (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r) (hab : a < b)
    (hp : p ∈ S ∩ Icc a b) :
    (b-a) * |splitSurplus W a b p| ≤
      (b-a) * splitSurplus W a b p + 4 * edgeExcess S l (fee W id 0) a b := by
  rcases le_or_gt 0 (splitSurplus W a b p) with he|he
  · rw [abs_of_nonneg he]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (edgeExcess_nonneg hs hl ha hb hab _))
  rw [abs_of_neg he]
  have hlt := sub_neg.mp he
  have hρ := lt_of_le_of_lt (abs_nonneg _) hlt
  have hap : a < p := lt_of_le_of_ne hp.2.1 (by
    rintro rfl
    simp [splitRadius] at hρ)
  have hpb : p < b := lt_of_le_of_ne hp.2.2 (by
    rintro rfl
    simp [splitRadius] at hρ)
  have hp' : p ∈ S ∩ Icc l r :=
    ⟨hp.1,ha.2.1.trans hp.2.1,hp.2.2.trans hb.2.2⟩
  have hh := split_saving (sub_pos.mpr hab)
    (mul_pos (sub_pos.mpr hap) (sub_pos.mpr hpb)) hlt.le
  have hg : -((b-a)*splitSurplus W a b p)/2 ≤
      -(fee W id 0 a p + fee W id 0 p b - fee W id 0 a b) := by
    rw [split_fee_identity W hap hpb]
    exact hh
  have h₁ := edgeExcess_nonneg hs hl ha hp' hap (fee W id 0)
  have h₂ := edgeExcess_nonneg hs hl hp' hb hpb (fee W id 0)
  unfold edgeExcess at *
  linarith only [hg,h₁,h₂]

theorem splitSurplus_abs_path {y : ℕ → ℝ} {m c d : ℕ}
    (hs : (S ∩ Icc l r).Finite) (hy : Route S l r y m)
    (hcd : c ≤ d) (hd : d ≤ m) (hc' : y c = a) (hd' : y d = b) (hab : a < b) :
    (∑ i ∈ Finset.Ico c d, (y (i+1)-y i) *
      (|splitSurplus W a b (y i)| + |splitSurplus W a b (y (i+1))|)) ≤
        pathCost (fee W id 0) y c d - fee W id 0 a b +
          8 * edgeExcess S l (fee W id 0) a b := by
  let E := edgeExcess S l (fee W id 0) a b
  let e := fun i => splitSurplus W a b (y i)
  have hl : l ∈ S := hy.left ▸ hy.mem 0 (Nat.zero_le _)
  have ha : a ∈ S ∩ Icc l r := hc' ▸ hy.site (hcd.trans hd)
  have hb : b ∈ S ∩ Icc l r := hd' ▸ hy.site hd
  have hp := sub_pos.mpr hab
  have h (i : ℕ) (hi : c ≤ i) (hi' : i ≤ d) : |e i| ≤ e i + 4*E/(b-a) := by
    have hi₀ : y i ∈ S ∩ Icc a b := by
      rw [← hc',← hd']
      exact ⟨hy.mem _ (hi'.trans hd),
        hy.mono.monotoneOn (hcd.trans hd) (hi'.trans hd) hi,
        hy.mono.monotoneOn (hi'.trans hd) hd hi'⟩
    rw [← sub_le_iff_le_add',le_div_iff₀' hp,mul_sub]
    linarith only [show (b-a)*|e i| ≤ (b-a)*e i + 4*E from
      splitSurplus_abs hs hl ha hb hab hi₀]
  have hinc (i : ℕ) (hi : i ∈ Finset.Ico c d) : y i < y (i+1) :=
    hy.inc _ ((Finset.mem_Ico.mp hi).2.trans_le hd)
  have hsum : ∑ i ∈ Finset.Ico c d, (y (i+1)-y i)*(8*E/(b-a)) = 8*E := by
    rw [← Finset.sum_mul,Finset.sum_Ico_sub y hcd,hd',hc',mul_div_cancel₀ _ hp.ne']
  refine le_trans ?_ (add_le_add (splitSurplus_path hcd W hinc hc' hd' hab) hsum.le)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hw := sub_pos.mpr (hinc i hi)
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  have h₁ : |e i| + |e (i+1)| ≤ e i + e (i+1) + 8*E/(b-a) := by
    rw [show 8*E/(b-a) = 4*E/(b-a) + 4*E/(b-a) by ring]
    linarith only [h i hi₁ hi₂.le,h (i+1) (by omega) hi₂]
  refine (mul_le_mul_of_nonneg_left h₁ hw.le).trans ?_
  rw [mul_add]
  exact add_le_add (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hw.le)) le_rfl

end OracleCount.GridCone
