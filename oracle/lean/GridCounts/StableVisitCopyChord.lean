module
public import GridCounts.StableVisitTube
public import GridCounts.StableVisitExteriorDomain
import Mathlib.Tactic

/-! # A strip test for the affine copy of an edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After translating the chord, half the exchange radius covers its offset
from the center. The other half is available for the candidate site.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visit_copy_chord {W V : ℝ → ℝ} {x y e f : ℝ} (h : x < y)
    (hx : W x = V x + (e+f*x)) (hy : W y = V y + (e+f*y)) (z : ℝ) :
    splitChord W z x y = splitChord V z x y + (e+f*z) := by
  have := sub_pos.mpr h
  unfold splitChord
  rw [hx,hy]
  field_simp
  ring

theorem visit_copy_origin {p w : Path × Path} {x y e f z d : ℝ} (h : x < y)
    (hx : linePath p x = linePath w x + (e + linePath p 0 - linePath w 0 + f*x))
    (hy : linePath p y = linePath w y + (e + linePath p 0 - linePath w 0 + f*y))
    (hd : d = e+f*z) :
    visitOrigin p z - (splitChord (visitOrigin w) z x y + d) =
      linePath p z - splitChord (linePath p) z x y := by
  rw [visit_copy_chord h hx hy,hd]
  unfold splitChord visitOrigin
  ring

theorem visit_copy_center {p w : Path × Path} {x y z D a c : ℝ}
    (h : |visitOrigin p z - (splitChord (visitOrigin w) z x y + (a-c))| ≤ D^2)
    (hc : |splitChord (linePath w) z x y - linePath w 0 - c| ≤ D^2) :
    |visitOrigin p z - a| ≤ 2*D^2 := by
  have he : splitChord (visitOrigin w) z x y =
      splitChord (linePath w) z x y - linePath w 0 := by
    unfold splitChord visitOrigin
    ring
  rw [he] at h
  rw [abs_le] at *
  constructor <;> linarith only [h,hc]

end OracleCount.GridCone
