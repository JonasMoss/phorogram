module
public import GridCounts.StableVisitAnchor
import Mathlib.Tactic

/-! # The affine difference between two anchor chords

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each chord is affine in time. Sampling heights from increments subtracts
the initial height from the whole chord.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem visitAnchorChord_linear {k : ℕ} (u : ℝ) (a c d e : Fin k) (v : Fin k → ℝ) :
    ∃ r s : ℝ, ∀ n : Fin k,
      visitAnchorChord u a c v n - visitAnchorChord u d e v n = r + s*(u*(n.val+1:ℕ)) := by
  let z (i : Fin k) := u*(i.val+1:ℕ)
  let m (i j : Fin k) := (v j-v i)/(z j-z i)
  refine ⟨(v a-m a c*z a) - (v d-m d e*z d),m a c-m d e,?_⟩
  intro n
  unfold visitAnchorChord m z
  ring

theorem visitAnchorChord_eq {k : ℕ} (p : Path × Path) (u : ℝ) (a c n : Fin k) :
    visitAnchorChord u a c (visitHeights (lineSteps k 0 u p)) n =
      splitChord (linePath p) (u*(n.val+1:ℕ)) (u*(a.val+1:ℕ)) (u*(c.val+1:ℕ)) - linePath p 0 := by
  rw [visitAnchorChord,visitHeights_steps,visitHeights_steps,splitChord]
  ring

end OracleCount.GridCone
