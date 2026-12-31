module
public import GridCounts.StableVisitWitness
public import GridCounts.StableVisitAnchor
import Mathlib.Tactic

/-! # Anchors certify every intervening knot in the strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The height error from the chord is unchanged when heights are measured
relative to the initial value. Apply the signed subpath tube bound.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem BestPath.visit_anchor_hit {k j l h i : ℕ} {p : Path × Path} {x : ℕ → ℝ}
    {u D v : ℝ} {a c n : Fin k}
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id v) x j)
    (hlh : l < h) (hj : h ≤ j) (hl : l ≤ i) (hi : i ≤ h)
    (hD : x h - x l ≤ D) (hv : ((h-l:ℕ):ℝ)*|v| ≤ D^3)
    (ha : x l = u*(a.val+1:ℕ)) (hc : x h = u*(c.val+1:ℕ)) (hn : x i = u*(n.val+1:ℕ)) :
    |visitHeights (lineSteps k 0 u p) n -
      visitAnchorChord u a c (visitHeights (lineSteps k 0 u p)) n| ≤ 2*D^2 := by
  refine le_trans ?_ ((ox.route rfl rfl).tube_knot hlh hj hl hi hD hv (ox.visit_direct hlh hj))
  rw [ha,hc,hn,visitAnchorChord,visitHeights_steps,visitHeights_steps,visitHeights_steps,splitChord]
  exact le_of_eq (congrArg abs (by ring))

end OracleCount.GridCone
