module
public import GridCounts.StableCrossTest
import Mathlib.Tactic

/-! # Interleaving an optimal edge

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. If the tested site of the competing route misses
the relative split band, the competing edge must carry a fixed
amount of reduced cost.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r a b c d D η s : ℝ} {W : ℝ → ℝ}

private theorem splitBand_or_far (hab : a < b) (hbc : b < c) (hD : splitRadius b a c ≤ D)
    (hs : splitGain (b-a) (c-b) |edgeTurn W a b c| ≤ 0) :
    splitBand W b D η a c ∨
      η*(b-a+(c-b)) ≤ |2*|edgeTurn W a b c|-(b-a+(c-b))| := by
  have hA := sub_pos.mpr hab
  have hB := sub_pos.mpr hbc
  have hC := sub_pos.mpr (hab.trans hbc)
  have hd := splitGain_deficit hA hB (abs_nonneg _) le_rfl hs
  rw [mul_zero,show b-a+(c-b) = c-a by ring] at hd
  have hl := nonpos_of_mul_nonpos_right hd (mul_pos hA hB)
  rw [show b-a+(c-b) = c-a by ring]
  by_cases he : 2*|edgeTurn W a b c| ≤ (1+η)*(c-a)
  · refine .inl ⟨hab,hbc,hD,?_⟩
    rw [edgeTurn_chord W hab hbc,abs_mul,abs_neg,abs_of_pos (by positivity :
      0 < (b-a)*(c-b)/(c-a)),splitRadius]
    have h₁ := mul_le_mul_of_nonneg_left (sub_nonpos.mp hl) (show
      0 ≤ (b-a)*(c-b)/(c-a) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ (b-a)*(c-b)/(c-a) by positivity)
    have h₃ := div_mul_cancel₀ ((b-a)*(c-b)) hC.ne'
    constructor <;> linarith only [h₁,h₂,h₃,congrArg (fun z => η*z) h₃]
  · exact .inr ((show η*(c-a) ≤ 2*|edgeTurn W a b c|-(c-a) by linarith only [he]).trans
      (le_abs_self _))

theorem cross_band_left (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hw : 0 < s)
    (hA : s ≤ b-a) (hB : s ≤ c-b) (hC : s ≤ d-c)
    (hcross : 0 ≤ (W b - splitChord W b a c)*(W c - splitChord W c b d))
    (hopt : edgeExcess S l (fee W id 0) a c = 0) (hD : splitRadius b a c ≤ D) :
    splitBand W b D η a c ∨ η*s^3 ≤ 8*edgeExcess S l (fee W id 0) b d := by
  have hab := sub_pos.mp (hw.trans_le hA)
  have hbc := sub_pos.mp (hw.trans_le hB)
  have hcd := sub_pos.mp (hw.trans_le hC)
  have h₁ := (edgeExcess_split hs hl ha hb hc hab hbc W).trans_eq hopt
  have h₂ := edgeExcess_split hs hl hb hc hd hbc hcd W
  have hz := edgeExcess_nonneg hs hl hb hd (hbc.trans hcd) (fee W id 0)
  have hg := edgeExcess_cross hs hl ha hb hc hd hab hbc hcd hcross
  rw [hopt,zero_add] at hg
  exact (splitBand_or_far hab hbc hD h₁).imp_right
    (crossGain_far hw hA hB hC (abs_nonneg _) (abs_nonneg _) hη hη₁ hz hg (h₁.trans hz) h₂)

theorem cross_band_right (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hw : 0 < s)
    (hA : s ≤ b-a) (hB : s ≤ c-b) (hC : s ≤ d-c)
    (hcross : 0 ≤ (W b - splitChord W b a c)*(W c - splitChord W c b d))
    (hopt : edgeExcess S l (fee W id 0) b d = 0) (hD : splitRadius c b d ≤ D) :
    splitBand W c D η b d ∨ η*s^3 ≤ 8*edgeExcess S l (fee W id 0) a c := by
  have hab := sub_pos.mp (hw.trans_le hA)
  have hbc := sub_pos.mp (hw.trans_le hB)
  have hcd := sub_pos.mp (hw.trans_le hC)
  have h₁ := edgeExcess_split hs hl ha hb hc hab hbc W
  have h₂ := (edgeExcess_split hs hl hb hc hd hbc hcd W).trans_eq hopt
  have hz := edgeExcess_nonneg hs hl ha hc (hab.trans hbc) (fee W id 0)
  have hg := edgeExcess_cross hs hl ha hb hc hd hab hbc hcd hcross
  rw [hopt,add_zero,crossGain_symm] at hg
  apply (splitBand_or_far hbc hcd hD h₂).imp_right
  rw [add_comm (c-b) (d-c)]
  rw [splitGain_symm] at h₁ h₂
  exact crossGain_far hw hC hB hA (abs_nonneg _) (abs_nonneg _) hη hη₁ hz hg (h₂.trans hz) h₁

end OracleCount.GridCone
