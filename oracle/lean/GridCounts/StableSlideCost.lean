module
public import GridCounts.StableCrossAlgebra
import Mathlib.Tactic

/-! # Moving an endpoint into the longer bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Split a short piece from the start of the longer bin and merge it
with its left neighbor. The merge can only decrease the quadratic
energy, so only the deviation from the longer chord needs control.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def slideFee (d z : ℝ) := d^3/12 + z^2/d

theorem fee_slide {a b : ℝ} (W : ℝ → ℝ) (h : a < b) :
    fee W id 0 a b = slideFee (b-a) (W b-W a) := by
  simp only [fee,energy,add_zero,targetBias_id h,slideFee]
  exact add_comm _ _

private theorem merge_energy {A h : ℝ} (hA : 0 < A) (hh : 0 < h) (X Y : ℝ) :
    (X+Y)^2/(A+h) ≤ X^2/A + Y^2/h := by
  field_simp
  linarith only [sq_nonneg (h*X-A*Y)]

private theorem split_energy {B h : ℝ} (hh : 0 < h) (hb : 0 < B-h) (s e : ℝ) :
    (h*s+e)^2/h + ((B-h)*s-e)^2/(B-h) = (B*s)^2/B + e^2/h + e^2/(B-h) := by
  have hB : 0 < B := by linarith
  field_simp
  ring

/-- The incoming height increment X is unrestricted. The gain in
the cubic term pays for the energy cost of the height error e. -/
theorem slide_cost_of_error_gap {A B h D s X e : ℝ}
    (hA : 0 < A) (hB : D ≤ B) (hD : 0 < D) (ha : A + 3*D/4 ≤ B)
    (hh : 0 < h) (hh' : h ≤ D/4) (he : |e| ≤ D*h/8) :
    slideFee (A+h) (X+h*s+e) + slideFee (B-h) ((B-h)*s-e) + D^2*h/16 ≤
      slideFee A X + slideFee B (B*s) := by
  have hb : h ≤ B-h := by linarith only [hB,hh',hD]
  have h₁ : e^2/h ≤ D^2*h/64 := by
    rw [div_le_iff₀ hh,← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans_eq (by ring)
  have h₂ := (div_le_div_of_nonneg_left (sq_nonneg e) hh hb).trans h₁
  have h₃ : D^2*h/8 ≤ (A^3+B^3-(A+h)^3-(B-h)^3)/12 := by
    have hsum : D ≤ A+B := by linarith only [hA,hB]
    have hdiff : D/2 ≤ B-A-h := by linarith only [ha,hh']
    have hp := mul_le_mul hsum hdiff (half_pos hD).le (hD.trans_le hsum).le
    linarith only [mul_le_mul_of_nonneg_right hp hh.le]
  unfold slideFee
  rw [add_assoc X]
  linarith only [merge_energy hA hh X (h*s+e),split_energy hh (hh.trans_le hb) s e,
    h₁,h₂,h₃,mul_pos (sq_pos_of_pos hD) hh]

theorem slide_cost_of_error {A B h D s X e : ℝ}
    (hA : 0 < A) (hB : D ≤ B) (hD : 0 < D) (ha : A ≤ D/4)
    (hh : 0 < h) (hh' : h ≤ D/4) (he : |e| ≤ D*h/8) :
    slideFee (A+h) (X+h*s+e) + slideFee (B-h) ((B-h)*s-e) + D^2*h/16 ≤
      slideFee A X + slideFee B (B*s) :=
  slide_cost_of_error_gap hA hB hD (by linarith only [ha,hB]) hh hh' he

theorem slide_cost {A B h D s v e : ℝ}
    (hA : 0 < A) (hB : D ≤ B) (hD : 0 < D) (ha : A ≤ D/4)
    (hh : 0 < h) (hh' : h ≤ D/4) (_hv : |v| ≤ D/8) (he : |e| ≤ D*h/16) :
    slideFee (A+h) (A*(s-v)+h*s+e) + slideFee (B-h) ((B-h)*s-e) + D^2*h/16 ≤
      slideFee A (A*(s-v)) + slideFee B (B*s) :=
  slide_cost_of_error hA hB hD ha hh hh' (by linarith only [he,mul_pos hD hh])

end OracleCount.GridCone
