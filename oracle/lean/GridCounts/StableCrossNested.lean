module
public import GridCounts.StableCrossTest
import Mathlib.Tactic

/-! # Exchanging two nested crossing edges

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Detrending by the longer chord makes its endpoint
heights zero. Opposite signs inside then ensure that swapping
the tails weakly lowers noise and strictly lowers bias.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r a b c d s : ℝ} {W : ℝ → ℝ}

private theorem fee_shear (W : ℝ → ℝ) (v : ℝ) (hab : a < b) :
    fee W id 0 a b =
      (W b-W a-v*(b-a))^2/(b-a)+(b-a)^3/12+2*v*(W b-W a)-v^2*(b-a) := by
  have h := sub_pos.mpr hab
  rw [fee,energy,add_zero,targetBias_id hab]
  field_simp
  ring

theorem nested_eq (W : ℝ → ℝ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let u := W b - splitChord W b a d
    let v := W c - splitChord W c a d
    fee W id 0 a d + fee W id 0 b c - fee W id 0 a c - fee W id 0 b d =
      (b-a)*(d-c)*((b-a)+2*(c-b)+(d-c))/4 +
      (v-u)^2/(c-b) - v^2/(c-a) - u^2/(d-b) := by
  let t := edgeSlope W a d
  let u := W b - splitChord W b a d
  let v := W c - splitChord W c a d
  have had := hab.trans (hbc.trans hcd)
  have h₀ : W d - W a - t*(d-a) = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (sub_pos.mpr had).ne').symm
  have h₁ : W b - W a - t*(b-a) = u := by
    unfold u t splitChord edgeSlope
    ring
  have h₂ : W c - W a - t*(c-a) = v := by
    unfold v t splitChord edgeSlope
    ring
  have h₃ : W c - W b - t*(c-b) = v-u := by linarith only [h₁,h₂]
  have h₄ : W d - W b - t*(d-b) = -u := by linarith only [h₀,h₁]
  dsimp only
  rw [fee_shear W t had,fee_shear W t hbc,fee_shear W t (hab.trans hbc),
    fee_shear W t (hbc.trans hcd),h₀,h₂,h₃,h₄]
  change _ = _ + (v-u)^2/(c-b) - v^2/(c-a) - u^2/(d-b)
  ring

theorem nestedCross.excess_bias (hn : nestedCross W s a b c d) (hw : 0 < s)
    (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (ha : a ∈ S ∩ Icc l r)
    (hb : b ∈ S ∩ Icc l r) (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r) :
    (b-a)*(d-c)*((b-a)+2*(c-b)+(d-c))/4 ≤ edgeExcess S l (fee W id 0) a d + edgeExcess S l (fee W id 0) b c := by
  obtain ⟨hA,hB,hC,hsign⟩ := hn
  have hab := sub_pos.mp (hw.trans_le hA)
  have hbc := sub_pos.mp (hw.trans_le hB)
  have hcd := sub_pos.mp (hw.trans_le hC)
  let u := W b - splitChord W b a d
  let v := W c - splitChord W c a d
  change u*v ≤ 0 at hsign
  have h₁ : v^2/(c-a) ≤ v^2/(c-b) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (hw.trans_le hB) (by linarith only [hab])
  have h₂ : u^2/(d-b) ≤ u^2/(c-b) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (hw.trans_le hB) (by linarith only [hcd])
  have h₃ : v^2/(c-b)+u^2/(c-b) ≤ (v-u)^2/(c-b) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hsign]) (hw.trans_le hB).le
  refine le_trans ?_ (edgeExcess_swap hs hl ha hb hd hc (hab.trans hbc) (hbc.trans hcd))
  rw [nested_eq W hab hbc hcd]
  change _ ≤ _ + (v-u)^2/(c-b) - v^2/(c-a) - u^2/(d-b)
  linarith only [h₁,h₂,h₃]

theorem nestedCross.excess (hn : nestedCross W s a b c d) (hw : 0 < s)
    (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (ha : a ∈ S ∩ Icc l r)
    (hb : b ∈ S ∩ Icc l r) (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r) :
    s^3 ≤ edgeExcess S l (fee W id 0) a d + edgeExcess S l (fee W id 0) b c := by
  refine le_trans ?_ (hn.excess_bias hw hs hl ha hb hc hd)
  obtain ⟨hA,hB,hC,_⟩ := hn
  have h₄ : s^3 ≤ (b-a)*(d-c)*((b-a)+2*(c-b)+(d-c))/4 := by
    have h₅ : 4*s ≤ (b-a)+2*(c-b)+(d-c) := by linarith only [hA,hB,hC]
    have h₆ := mul_le_mul (mul_le_mul hA hC hw.le (hw.trans_le hA).le) h₅ (by positivity)
      (mul_nonneg (hw.trans_le hA).le (hw.trans_le hC).le)
    linarith only [h₆]
  exact h₄

theorem nestedCross.excess_length (hn : nestedCross W s a b c d) (hw : 0 < s)
    (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (ha : a ∈ S ∩ Icc l r)
    (hb : b ∈ S ∩ Icc l r) (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r) :
    (d-a)*(s^2/4) ≤ edgeExcess S l (fee W id 0) a d + edgeExcess S l (fee W id 0) b c := by
  refine le_trans ?_ (hn.excess_bias hw hs hl ha hb hc hd)
  obtain ⟨hA,hB,hC,_⟩ := hn
  have h₁ : d-a ≤ (b-a)+2*(c-b)+(d-c) := by linarith
  have h₂ := mul_le_mul (mul_le_mul hA hC hw.le (hw.le.trans hA)) h₁
    (by linarith) (mul_nonneg (hw.le.trans hA) (hw.le.trans hC))
  linarith only [h₂]

end OracleCount.GridCone
