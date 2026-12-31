module
public import GridCounts.ConeLattice
import Mathlib.Tactic

/-! # Cost identities for interleaved edges

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Subtracting the central secant slope leaves each gain
unchanged. The resulting quadratic depends on two changes of slope.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def edgeSlope (W : ℝ → ℝ) (a b : ℝ) := (W b - W a)/(b-a)

/-- Signed slope change at the middle site. -/
def edgeTurn (W : ℝ → ℝ) (a b c : ℝ) := edgeSlope W b c - edgeSlope W a b

/-- The cost saved by inserting the middle site in an edge. -/
def splitGain (A B x : ℝ) :=
  (A+B)*A*B/4 - A*B/(A+B)*x^2

/-- The cost saved by swapping the tails of two interleaved edges. -/
def crossGain (A B C x y : ℝ) :=
  A*C/(A+B+C) * (A/(A+B)*x^2 + 2*x*y + C/(B+C)*y^2 -
    (A+B+C)*(A+2*B+C)/4)

variable {a b c d A B C : ℝ}

theorem splitGain_symm (A B x : ℝ) : splitGain A B x = splitGain B A x := by
  unfold splitGain
  rw [add_comm A B,mul_comm A B]
  ring

theorem crossGain_symm (A B C x y : ℝ) : crossGain A B C x y = crossGain C B A y x := by
  unfold crossGain
  rw [add_comm A B,add_comm B C,show B + A + C = C + B + A by ring]
  ring

private theorem splitGain_eq (hA : 0 < A) (hB : 0 < B) (x y : ℝ) :
    (x+y)^2/(A+B)+(A+B)^3/12 - (x^2/A+A^3/12) - (y^2/B+B^3/12) =
      splitGain A B |y/B-x/A| := by
  unfold splitGain
  rw [sq_abs]
  field_simp
  ring

theorem fee_splitGain (W : ℝ → ℝ) (hab : a < b) (hbc : b < c) :
    fee W id 0 a c - fee W id 0 a b - fee W id 0 b c =
      splitGain (b-a) (c-b) |edgeTurn W a b c| := by
  simp only [fee,energy,add_zero,targetBias_id hab,targetBias_id hbc,targetBias_id (hab.trans hbc),
    edgeTurn,edgeSlope]
  simpa only [sub_add_sub_cancel'] using
    splitGain_eq (sub_pos.mpr hab) (sub_pos.mpr hbc) (W b-W a) (W c-W b)

private theorem crossGain_eq (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (S x y : ℝ) :
    ((S*(A+B)-A*x)^2/(A+B)+(A+B)^3/12) +
      ((S*(B+C)+C*y)^2/(B+C)+(B+C)^3/12) -
      ((S*(A+B+C)-A*x+C*y)^2/(A+B+C)+(A+B+C)^3/12) -
      ((S*B)^2/B+B^3/12) = crossGain A B C x y := by
  unfold crossGain
  field_simp
  ring

theorem fee_crossGain (W : ℝ → ℝ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    fee W id 0 a c + fee W id 0 b d - fee W id 0 a d - fee W id 0 b c =
      crossGain (b-a) (c-b) (d-c) (edgeTurn W a b c) (edgeTurn W b c d) := by
  let S := edgeSlope W b c
  let x := edgeTurn W a b c
  let y := edgeTurn W b c d
  have h (u v : ℝ) (huv : u < v) : edgeSlope W u v * (v-u) = W v-W u :=
    div_mul_cancel₀ _ (sub_pos.mpr huv).ne'
  have h₁ : S*(c-a)-(b-a)*x = W c-W a := by
    unfold S x edgeTurn
    linarith only [h a b hab,h b c hbc]
  have h₂ : S*(d-b)+(d-c)*y = W d-W b := by
    unfold S y edgeTurn
    linarith only [h b c hbc,h c d hcd]
  have h₃ : S*(d-a)-(b-a)*x+(d-c)*y = W d-W a := by
    unfold S x y edgeTurn
    linarith only [h a b hab,h b c hbc,h c d hcd]
  have he := crossGain_eq (sub_pos.mpr hab) (sub_pos.mpr hbc) (sub_pos.mpr hcd) S x y
  rw [show b-a+(c-b) = c-a by ring,show c-b+(d-c) = d-b by ring,
    show c-a+(d-c) = d-a by ring,h₁,h₂,h₃,show S*(c-b) = _ from h b c hbc] at he
  simp only [fee,energy,add_zero,targetBias_id (hab.trans hbc),targetBias_id hbc,
    targetBias_id (hab.trans (hbc.trans hcd)),targetBias_id (hbc.trans hcd)]
  exact he

end OracleCount.GridCone
