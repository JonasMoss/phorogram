module
public import GridCounts.StableCrossAlgebra
import Mathlib.Tactic

/-! # Quantitative cost of crossing away from a split tie

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. The two slope changes at a crossing have the same sign.
If neither insertion helps much, their magnitudes are at least
half the span up to a small error. A larger turn then forces
the exchange to save a definite amount.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {A B C x y z s η : ℝ}

/-- Cost of being below the split threshold. -/
theorem splitGain_deficit (hA : 0 < A) (hB : 0 < B) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hg : splitGain A B x ≤ z) : A*B*((A+B)/2-x) ≤ 2*z := by
  rcases le_total ((A+B)/2) x with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
      (by positivity)
  · have hh : 0 ≤ A*B*x*((A+B)/2-x)/(A+B) :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (by positivity)
    have he : 2*splitGain A B x - A*B*((A+B)/2-x) =
        2*(A*B*x*((A+B)/2-x)/(A+B)) := by
      unfold splitGain
      field_simp
      ring
    linarith only [hh,he,hg]

private theorem crossGain_lower {δ D : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ (A+B)/2) (hD : 0 ≤ D)
    (hx : (A+B)/2 + δ ≤ x) (hy : (B+C)/2 - D ≤ y) (hy₀ : 0 ≤ y) :
    A*C*(δ-2*D) ≤ crossGain A B C x y := by
  let X := (A+B)/2
  let Y := (B+C)/2
  have h₁ : A*δ ≤ A/(A+B)*(x^2-X^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    unfold X
    linarith only [sq_nonneg (x-(A+B)/2),mul_le_mul_of_nonneg_left hx
      (show 0 ≤ A+B by positivity)]
  have h₂ : -(C*D) ≤ C/(B+C)*(y^2-Y^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),neg_mul,mul_assoc,← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hC.le
    unfold Y
    linarith only [sq_nonneg (y-(B+C)/2),mul_le_mul_of_nonneg_left hy
      (show 0 ≤ B+C by positivity)]
  have h₃ : (X+δ)*(Y-D) ≤ x*y :=
    (mul_le_mul_of_nonneg_left hy (show 0 ≤ X+δ by unfold X; positivity)).trans
      (mul_le_mul_of_nonneg_right hx hy₀)
  have he : A/(A+B)*X^2+2*X*Y+C/(B+C)*Y^2 = (A+B+C)*(A+2*B+C)/4 := by
    unfold X Y
    field_simp
    ring
  unfold crossGain
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [X,Y] at h₁ h₂ h₃ he
  linarith only [h₁,h₂,h₃,he,mul_le_mul_of_nonneg_right hδ₁ hD,mul_nonneg hC.le hD]

/-- If the first turn is far above threshold then the exchange gain
or the other split gain is large. No comparability of the spacings
is needed. -/
theorem crossGain_high (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hy : 0 ≤ y)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hz : 0 ≤ z) (hg : crossGain A B C x y ≤ z)
    (hs : splitGain B C y ≤ z) (hx : η*(A+B) ≤ 2*x-(A+B)) :
    η*A*B*C ≤ 8*z := by
  let D := 2*z/(B*C)
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : (B+C)/2-D ≤ y := by
    rw [sub_le_comm]
    exact (le_div_iff₀' (by positivity)).mpr (splitGain_deficit hB hC hy hz hs)
  have h := (crossGain_lower (δ := η*((A+B)/2)) hA hB hC
    (by positivity) (mul_le_of_le_one_left (by positivity) hη₁) hD
    (by linarith only [hx]) hD' hy).trans hg
  have he : D*(B*C) = 2*z := div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < A+B by positivity)
  linarith only [mul_le_mul_of_nonneg_left h hB.le,congrArg (fun v => A*v) he,
    mul_nonneg hB.le hz]

/-- One turn outside its relative η shell costs at least ηs³/8
when all three spacings are at least s. -/
theorem crossGain_far (hs : 0 < s) (hA : s ≤ A) (hB : s ≤ B) (hC : s ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hz : 0 ≤ z)
    (hg : crossGain A B C x y ≤ z) (h₁ : splitGain A B x ≤ z) (h₂ : splitGain B C y ≤ z)
    (hf : η*(A+B) ≤ |2*x-(A+B)|) : η*s^3 ≤ 8*z := by
  have ha := hs.trans_le hA
  have hb := hs.trans_le hB
  have hc := hs.trans_le hC
  have hp : η*s^3 ≤ η*A*B*s := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    gcongr
  rcases le_abs.mp hf with h|h
  · exact hp.trans ((mul_le_mul_of_nonneg_left hC (by positivity)).trans
      (crossGain_high ha hb hc hy hη hη₁ hz hg h₂ h))
  · have hd := splitGain_deficit ha hb hx hz h₁
    have hle := mul_le_mul_of_nonneg_left
      (show η*s ≤ 2*((A+B)/2-x) by
        linarith only [h,mul_le_mul_of_nonneg_left (show s ≤ A+B by linarith) hη])
      (show 0 ≤ A*B by positivity)
    linarith only [hp,hd,hle,hz]

end OracleCount.GridCone
