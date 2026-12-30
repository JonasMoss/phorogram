module
public import GridCounts.StableVisitRecordData
import Mathlib.Tactic

/-! # Optimal subpaths on the records of the two strips

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Inside the chosen group, take either record and suppose its center
is the chord through two optimal knots. Every knot between them in
the group passes the height test. A section whose knots all belong
to the group therefore remains optimal on that record.
-/

open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {S : Set (Fin k)} {C : Fin k → ℝ} {u D v : ℝ}
  {p : Path × Path} {x : ℕ → ℝ} {j l h a b : ℕ}

def visitStripData (S : Set (Fin k)) (D : ℝ) (C w : Fin k → ℝ) (n : Fin k) : Option ℝ :=
  if n ∈ S then visitPayload (2*D^2) (C n) (w n) else none

theorem VisitScheme.record_left (T : VisitScheme k) (D : ℝ) (U : Set (Fin k))
    (v : Fin k → ℝ) :
    (fun n => (T.record D U v n).1) =
      visitStripData (T.sites ∩ U) D (T.left (visitHeights v)) (visitHeights v) := by
  funext n
  unfold record visitStripData
  split <;> rfl

theorem VisitScheme.record_right (T : VisitScheme k) (D : ℝ) (U : Set (Fin k))
    (v : Fin k → ℝ) :
    (fun n => (T.record D U v n).2) =
      visitStripData (T.sites ∩ U) D (T.right (visitHeights v)) (visitHeights v) := by
  funext n
  unfold record visitStripData
  split <;> rfl

theorem BestPath.visit_record_strip
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id v) x j)
    (hu : 0 < u) (hlh : l < h) (hj : h ≤ j) (hl : l ≤ a) (hab : a ≤ b) (hh : b ≤ h)
    (hD : x h - x l ≤ D) (hv : (↑(h-l):ℝ)*|v| ≤ D^3)
    (hm : ∀ i, a ≤ i → i ≤ b → ∃ n ∈ S, x i = u*(n.val+1:ℕ))
    (hc : ∀ n ∈ S, C n = splitChord (linePath p) (u*(n.val+1:ℕ)) (x l) (x h) - linePath p 0) :
    let r := visitStripData S D C (visitHeights (lineSteps k 0 u p))
    BestPath (visitRecordSites u r) (fee (visitRecordHeight u r) id v)
      (fun i => x (a+i)) (b-a) := by
  let d := (linePath p (x h) - linePath p (x l))/(x h - x l)
  let c := linePath p (x l) - d*x l
  have he (n) (hn : n ∈ S) :
      visitHeights (lineSteps k 0 u p) n - C n =
        linePath p (u*(n.val+1:ℕ)) - splitChord (linePath p) (u*(n.val+1:ℕ)) (x l) (x h) := by
    rw [visitHeights_steps,hc n hn,sub_sub_sub_cancel_right]
  refine ox.visit_record (c:=c) (d:=d) hab (hh.trans hj) hu ?_ ?_
  · intro i hi hi'
    obtain ⟨n,hn,hx⟩ := hm i hi hi'
    have H := (ox.route rfl rfl).tube_knot hlh hj (hl.trans hi) (hi'.trans hh) hD hv
      (ox.visit_direct hlh hj)
    refine ⟨n,hx,linePath p (x i) - splitChord (linePath p) (x i) (x l) (x h),?_⟩
    rw [visitStripData,ite_eq_left hn,visitPayload,he n hn,← hx,ite_eq_left H]
  intro n e hn
  unfold visitStripData visitPayload at hn
  split at hn
  · rw [he n ‹n ∈ S›] at hn
    split at hn
    · rw [← Option.some.inj hn,splitChord]
      unfold c d
      ring
    contradiction
  contradiction

end OracleCount.GridCone
