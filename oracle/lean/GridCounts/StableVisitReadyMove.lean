module
public import GridCounts.StableVisitCandidateWindow
public import GridCounts.StableVisitHeights
import Mathlib.Tactic

/-! # Moving sampled heights at any collection of candidate sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use only the sites actually moved. Both the size and the increment
cutoff come from the common candidate bound, even when a different
pair of chords is used at every site.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k P r i j m : ℕ} {p : Path × Path} {b D u K J H κ : ℝ}
  {x y : ℕ → ℝ}

theorem visitHeights_steps (k : ℕ) (u : ℝ) (p : Path × Path) (n : Fin k) :
    visitHeights (lineSteps k 0 u p) n = linePath p (u*(n.val+1:ℕ)) - linePath p 0 := by
  change (gridPath ∘ lineSteps k 0 u) p n.succ = _
  rw [← lineGrid_eq,lineGrid,zero_add,Fin.val_succ]

theorem visitReady.move (hr : visitReady u b P r (linePath p) D K J H κ x j y m i)
    (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H) (z : ℕ → ℝ)
    (hz : z 0 = 0) (hend : ∀ n, k < n → z n = 0)
    (hm : ∀ n : Fin k, z (n.val+1) ≠ 0 →
      let s := u*(n.val+1:ℕ)
      (visitCandidate b P r (linePath p) D x j i s ∨ visitCandidate b P r (linePath p) D y m i s) ∧
      |z (n.val+1)| ≤ κ*√u) :
    let v := lineSteps k 0 u p
    normalDensity 0 (fun _ => u.toNNReal) v ≤
      exp (4*J*κ*(H+κ)) * normalDensity 0 (fun _ => u.toNNReal) (visitMove v z) := by
  let I := (range (k+1)).filter fun n => z n ≠ 0
  have he (n) (hn : n ∈ I) :
      (visitCandidate b P r (linePath p) D x j i (u*n) ∨
        visitCandidate b P r (linePath p) D y m i (u*n)) ∧ |z n| ≤ κ*√u := by
    obtain ⟨hg,hn⟩ := mem_filter.mp hn
    cases n with
    | zero => exact (hn hz).elim
    | succ n => exact hm ⟨n,Nat.lt_of_succ_lt_succ (mem_range.mp hg)⟩ hn
  obtain ⟨hI,hv⟩ := hr.2.1.steps (k:=k) hu (I:=I) (fun n hn => (he n hn).1)
  refine visit_move_density hu hκ.le hH.le _ _ hI ?_ (fun n hn => (he n hn).2) hv
  intro n hn
  by_cases hl : k < n
  · exact hend n hl
  exact Classical.byContradiction fun h => hn (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

end OracleCount.GridCone
