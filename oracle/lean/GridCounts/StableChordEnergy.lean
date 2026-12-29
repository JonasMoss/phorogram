module
public import GridCounts.StableDetourMark
import Mathlib.Tactic

/-! # Energy needed for a departure from the chord

For oracle/notes/ratio-one-general.md §8, zero-price stability.
The two slopes can be compared with any common slope. Subtracting
their weighted mean minimizes the total squared error. The harmonic
width relating the chord error to the slope change is at most the
incoming width, regardless of the outgoing width.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem chord_variance {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (x y v : ℝ) :
    A*C/(A+C) * (y-x)^2 ≤ A*(x-v)^2 + C*(y-v)^2 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (A*(x-v)+C*(y-v))]

theorem chord_energy {W : ℝ → ℝ} {a B l p r : ℝ}
    (hl : l < p) (hr : p < r) (ha : 0 < a) (hB : 0 < B) (hw : p-l ≤ B)
    (hc : a ≤ |W p - splitChord W p l r|) (v : ℝ) :
    a^2/(2*B) ≤ (p-l)/2*(edgeSlope W l p - v)^2 + (r-p)/2*(edgeSlope W p r - v)^2 := by
  let h := (p-l)*(r-p)/(r-l)
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hl.trans hr)
  have hh : h ≤ B := by
    refine le_trans ((div_le_iff₀ h₃).mpr ?_) hw
    exact mul_le_mul_of_nonneg_left (by linarith only [hl]) h₁.le
  have hs := pow_le_pow_left₀ ha.le hc 2
  rw [sq_abs,edgeTurn_chord W hl hr,mul_pow,neg_sq] at hs
  have hv := chord_variance h₁ h₂ (edgeSlope W l p) (edgeSlope W p r) v
  rw [show p-l+(r-p) = r-l by ring] at hv
  rw [div_le_iff₀ (by positivity)]
  calc
    a^2 ≤ h^2*(edgeTurn W l p r)^2 := hs
    _ ≤ B*h*(edgeTurn W l p r)^2 := by
      rw [sq h]
      have hp : 0 < h := by unfold h; positivity
      gcongr
    _ ≤ _ := by
      unfold h edgeTurn
      linarith only [mul_le_mul_of_nonneg_left hv hB.le]

end OracleCount.GridCone
