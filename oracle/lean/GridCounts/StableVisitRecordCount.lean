module
public import GridCounts.StableVisitRecordData
public import GridCounts.TieDiscrepancy
public import GridCounts.GaussPrice
import Mathlib.Tactic

/-! # Optimal counts read at a common price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Allow the endpoints to depend on the record. At the larger of two
prices the least available count is a lower bound for both sections,
even if the sections are selected from different global paths.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {r : Fin k → Option ℝ} {u v w : ℝ} {x : ℕ → ℝ} {j : ℕ}

abbrev VisitEnds (k : ℕ) := (Fin k → Option ℝ) → ℝ → ℝ → Prop

def visitRecordBins (u w : ℝ) (Q : VisitEnds k) (r : Fin k → Option ℝ) : Set ℕ :=
  {j | ∃ a b, Q r a b ∧ j ∈ optimalBins (visitRecordSites u r) a b
    (fee (visitRecordHeight u r) id w)}

def visitRecordMin (u w : ℝ) (Q : VisitEnds k) (r : Fin k → Option ℝ) : ℕ :=
  sInf (visitRecordBins u w Q r)

theorem visitRecordSites_finite (u : ℝ) (r : Fin k → Option ℝ) :
    (visitRecordSites u r).Finite := by
  refine (Set.finite_range fun n : Fin k => u*(n.val+1:ℕ)).subset ?_
  rintro _ ⟨n,rfl,_⟩
  exact ⟨n,rfl⟩

variable {Q : VisitEnds k}

theorem BestPath.visit_record_bins
    (ox : BestPath (visitRecordSites u r) (fee (visitRecordHeight u r) id w) x j)
    (h : Q r (x 0) (x j)) : j ∈ visitRecordBins u w Q r :=
  ⟨_,_,h,x,ox,rfl,rfl⟩

/-- The witness can use a different admissible pair of endpoints. -/
theorem BestPath.visit_record_min
    (ox : BestPath (visitRecordSites u r) (fee (visitRecordHeight u r) id v) x j)
    (h : Q r (x 0) (x j)) (hv : v ≤ w) :
    visitRecordMin u w Q r ∈ visitRecordBins u w Q r ∧ visitRecordMin u w Q r ≤ j := by
  suffices ∃ n ∈ visitRecordBins u w Q r, n ≤ j by
    obtain ⟨n,hn,hj⟩ := this
    exact ⟨Nat.sInf_mem ⟨n,hn⟩,(Nat.sInf_le hn).trans hj⟩
  rcases hv.eq_or_lt with rfl|hvw
  · exact ⟨_,ox.visit_record_bins h,le_rfl⟩
  by_cases hj : j = 0
  · subst j
    have hy : BestPath (visitRecordSites u r) (fee (visitRecordHeight u r) id w) x 0 := by
      refine ⟨ox.mem,ox.inc,?_⟩
      intro y m hl hr hm hi
      have he : m = 0 := by
        by_contra! hne
        have hm' : StrictMonoOn y (Set.Iic m) :=
          strictMonoOn_of_lt_succ (Set.ordConnected_Iic) (fun i _ _ hs => hi i hs)
        exact (hm' (Set.mem_Iic.mpr (Nat.zero_le m)) Set.self_mem_Iic (Nat.pos_of_ne_zero hne)).ne (hl.trans hr.symm)
      subst m
      simp [pathCost]
    exact ⟨_,hy.visit_record_bins h,le_rfl⟩
  obtain ⟨m,y,oy,hl,hr⟩ := optimalBins_nonempty
    ((visitRecordSites_finite u r).inter_of_left (Icc (x 0) (x j)))
    (ox.mem 0 (Nat.zero_le j)) (ox.mem j le_rfl) (ox.mono (Nat.pos_of_ne_zero hj) le_rfl)
    (fee (visitRecordHeight u r) id w)
  exact ⟨m,⟨_,_,h,y,oy,hl,hr⟩,ox.count_antitone oy hl.symm hr.symm hvw⟩

end OracleCount.GridCone
