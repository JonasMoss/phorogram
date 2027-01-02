module
public import GridCounts.StableVisitTransport
import Mathlib.Tactic

/-! # Restricting a strip exchange to any subset of the sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
All restricted exchanges use the original centers. The defining
choices of a path and a block are needed only at the source.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {D u K J H κ : ℝ} {S : VisitScheme k} {v : Fin k → ℝ}

def VisitScheme.restrict (S : VisitScheme k) (U : Set (Fin k)) : VisitScheme k where
  sites := S.sites ∩ U
  left := S.left
  right := S.right
  left_m := S.left_m
  right_m := S.right_m
  fixed := fun v w h => S.fixed v w (fun i hi => h i (fun hm => hi hm.1))

theorem VisitScheme.fits.restrict (h : S.fits u D K J H κ v) (U : Set (Fin k)) :
    (S.restrict U).fits u D K J H κ v := by
  obtain ⟨p,b,P,r,x,y,j,m,L,C,hv,hL,hr,ha⟩ := h
  exact ⟨p,b,P,r,x,y,j,m,L,C,hv,hL,hr,fun n hn => ha n hn.1⟩

theorem VisitScheme.fits.gap (h : S.fits u D K J H κ v) {i : Fin k} (hi : i ∈ S.sites) :
    2*(2*D^2) < |S.right (visitHeights v) i - S.left (visitHeights v) i| := by
  obtain ⟨p,b,P,r,x,y,j,m,L,C,hv,hL,hr,ha⟩ := h
  obtain ⟨n,hn,hx,hy⟩ := ha i hi
  exact ((hr n hn).gap hx hy).1

theorem VisitScheme.restrict_heights (S : VisitScheme k) (U : Set (Fin k)) (D : ℝ) (v : Fin k → ℝ) :
    visitHeights ((S.restrict U).swap D v) =
      visitExchange (S.sites ∩ U) (2*D^2) S.left S.right (visitHeights v) :=
  visitLift_heights _ _

theorem VisitScheme.fixed_centers (S : VisitScheme k) (U : Set (Fin k)) (D : ℝ) (v : Fin k → ℝ) :
    let w := visitHeights ((S.restrict U).swap D v)
    S.left w = S.left (visitHeights v) ∧ S.right w = S.right (visitHeights v) := by
  apply S.fixed
  intro i hi
  simp [S.restrict_heights,visitExchange,hi]

end OracleCount.GridCone
