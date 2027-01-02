module
public import GridCounts.StableCrossNested
public import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Crossings with close endpoints

For oracle/notes/ratio-one-general.md §8, zero-price stability.
If the vertical discrepancies at both ends of an overlap are large,
the mixed term in the exchange gain pays for the crossing. For
interleaved bins one small spacing controls the lost cubic bias.
For nested bins the bias favours the exchange for all spacings.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {A B C x y h D s : ℝ}

private theorem interleave_mixed (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 < h) (hu : h ≤ A*B/(A+B)*x)
    (hv : h ≤ B*C/(B+C)*y) :
    h^2 ≤ A*C/(A+B+C)*(x*y)*B := by
  have hf : B/((A+B)*(B+C)) ≤ 1/(A+B+C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos ha hc]
  calc
    h^2 = h*h := by ring
    _ ≤ A*B/(A+B)*x * (B*C/(B+C)*y) := mul_le_mul hu hv hh.le (hh.le.trans hu)
    _ = A*C*B*(x*y)*(B/((A+B)*(B+C))) := by rw [div_mul_eq_div_div]; ring
    _ ≤ A*C*B*(x*y)*(1/(A+B+C)) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = A*C/(A+B+C)*(x*y)*B := by ring

private theorem interleave_bias (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hD : 0 < D) (hs : 0 < s) (hu : A+B ≤ D) (hv : B+C ≤ D)
    (hm : A ≤ s ∨ B ≤ s ∨ C ≤ s) :
    A*C*(A+2*B+C)/4*B ≤ s*D^3 := by
  have ha' : A ≤ D := by linarith only [hu,hb]
  have hb' : B ≤ D := by linarith only [hu,ha]
  have hc' : C ≤ D := by linarith only [hv,hb]
  have hw : A*B*C ≤ s*D*D := by
    rcases hm with h|h|h
    · gcongr
    · rw [mul_comm A B]
      gcongr
    · rw [mul_comm _ C,← mul_assoc]
      gcongr
  have hp : (A+2*B+C)/4 ≤ D := by linarith only [hu,hv,hD]
  linarith only [mul_le_mul hw hp (by positivity) (by positivity)]

private theorem interleave_gain (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 < h) (hD : 0 < D) (hs : 0 < s)
    (hsD : s*D^3 ≤ h^2) (h₁ : A+B ≤ D) (h₂ : B+C ≤ D)
    (hm : A ≤ s ∨ B ≤ s ∨ C ≤ s)
    (hu : h ≤ A*B/(A+B)*x) (hv : h ≤ B*C/(B+C)*y) :
    h^2/D ≤ crossGain A B C x y := by
  have hmixed := interleave_mixed ha hb hc hx hy hh hu hv
  have hcost := (interleave_bias ha hb hc hD hs h₁ h₂ hm).trans hsD
  have hrem : 0 ≤ A*C/(A+B+C)*(A/(A+B)*x^2+C/(B+C)*y^2) := by positivity
  have heq : crossGain A B C x y =
      A*C/(A+B+C)*(A/(A+B)*x^2+C/(B+C)*y^2) +
      2*(A*C/(A+B+C)*(x*y)) - A*C*(A+2*B+C)/4 := by
    unfold crossGain
    field_simp
    ring
  refine (div_le_div_of_nonneg_left (sq_nonneg _) hb (by linarith only [h₁,ha] : B ≤ D)).trans ?_
  rw [div_le_iff₀ hb,heq]
  linarith only [hmixed,hcost,mul_nonneg hrem hb.le]

variable {W : ℝ → ℝ} {S : Set ℝ} {l r a b c d : ℝ}

theorem interleave_close (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hh : 0 < h) (hD : 0 < D)
    (hs' : 0 < s) (hsD : s*D^3 ≤ h^2) (h₁ : c-a ≤ D) (h₂ : d-b ≤ D)
    (hsmall : b-a ≤ s ∨ c-b ≤ s ∨ d-c ≤ s)
    (hu : h ≤ |W b - splitChord W b a c|) (hv : h ≤ |W c - splitChord W c b d|)
    (hsign : 0 ≤ (W b - splitChord W b a c)*(W c - splitChord W c b d)) :
    h^2/D ≤ edgeExcess S l (fee W id 0) a c + edgeExcess S l (fee W id 0) b d := by
  have hA := sub_pos.mpr hab
  have hB := sub_pos.mpr hbc
  have hC := sub_pos.mpr hcd
  rw [edgeTurn_chord W hab hbc,abs_mul,abs_neg,abs_of_pos
    (div_pos (mul_pos hA hB) (sub_pos.mpr (hab.trans hbc)))] at hu
  rw [edgeTurn_chord W hbc hcd,abs_mul,abs_neg,abs_of_pos
    (div_pos (mul_pos hB hC) (sub_pos.mpr (hbc.trans hcd)))] at hv
  refine le_trans ?_ (edgeExcess_cross hs hl ha hb hc hd hab hbc hcd hsign)
  refine interleave_gain hA hB hC (abs_nonneg _) (abs_nonneg _) hh hD hs' hsD
    (by linarith only [h₁]) (by linarith only [h₂]) hsmall ?_ ?_
  · rwa [show b-a+(c-b) = c-a by ring]
  · rwa [show c-b+(d-c) = d-b by ring]

theorem nested_close (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hh : 0 < h) (hD : 0 < D)
    (h₁ : c-b ≤ D)
    (hu : h ≤ |W b - splitChord W b a d|) (hv : h ≤ |W c - splitChord W c a d|)
    (hsign : (W b - splitChord W b a d)*(W c - splitChord W c a d) ≤ 0) :
    h^2/D ≤ edgeExcess S l (fee W id 0) a d + edgeExcess S l (fee W id 0) b c := by
  let u := W b - splitChord W b a d
  let v := W c - splitChord W c a d
  change u*v ≤ 0 at hsign
  have hB := sub_pos.mpr hbc
  have hsq : h^2 ≤ -(u*v) := by
    rw [sq,← abs_of_nonpos hsign,abs_mul]
    exact mul_le_mul hu hv hh.le (abs_nonneg _)
  have h₂ : v^2/(c-a) ≤ v^2/(c-b) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hB (by linarith only [hab])
  have h₃ : u^2/(d-b) ≤ u^2/(c-b) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hB (by linarith only [hcd])
  have h₄ : v^2/(c-b)+u^2/(c-b)+h^2/(c-b) ≤ (v-u)^2/(c-b) := by
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hsq,hsign]) hB.le
  have h₅ : 0 ≤ (b-a)*(d-c)*((b-a)+2*(c-b)+(d-c))/4 := by
    have := sub_pos.mpr hab
    have := sub_pos.mpr hcd
    positivity
  have h₆ : h^2/D ≤ h^2/(c-b) := by
    rw [div_le_div_iff₀ hD hB]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  refine le_trans ?_ (edgeExcess_swap hs hl ha hb hd hc (hab.trans hbc) (hbc.trans hcd))
  rw [nested_eq W hab hbc hcd]
  change h^2/D ≤ _ + (v-u)^2/(c-b) - v^2/(c-a) - u^2/(d-b)
  linarith only [h₂,h₃,h₄,h₅,h₆]

end OracleCount.GridCone
