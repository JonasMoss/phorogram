module
public import GridCounts.StableVisitCutSmall
public import GridCounts.StableVisitCutGap
import Mathlib.Tactic

/-! # Every expensive meeting costs one reference exception

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use only the original sample to identify charged bins. Neither
the slope of the shift nor the choice of the partner is needed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {W V : ℝ → ℝ} {p v s u e f D : ℝ} {x y : ℕ → ℝ} {G : ℕ → ℝ}
  {i l j m a b c d : ℕ}

theorem visitMeet.fee_bound (h : visitMeet V (x i) (x (i+1)) (y l) (y (l+1)))
    (hu : 0 < u) (hv : 0 < v) (hp : 16*D*max p 0 ≤ s*v)
    (hx : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hy : BestPath (latticeSites 0 u) (fee V id p) y m)
    (hi : i < j) (hl : l < m) (hx' : x (i+1)-x i ≤ D) (hy' : y (l+1)-y l ≤ D)
    (ha : V (x i) = W (x i) - (e + f*x i))
    (hb : V (x (i+1)) = W (x (i+1)) - (e + f*x (i+1)))
    (hc : V (y l) = W (y l) - (e + f*y l))
    (hd : V (y (l+1)) = W (y (l+1)) - (e + f*y (l+1)))
    (hn : i ∉ rimBins W u s (2*D^2) x j) :
    visitCrossFee (fee V id p) (x i) (x (i+1)) (y l) (y (l+1)) ≤ v/4 := by
  by_cases ht : visitCut V p v (x i) (x (i+1)) (y l) (y (l+1))
  · exact ht.fee_bound hv hx hy hi hl ha hb hc hd
  by_contra! hg
  have h₀ := (show (0:ℝ) ≤ v/4 by positivity).trans hg.le
  apply hn
  refine mem_filter.mpr ⟨mem_range.mpr hi,?_⟩
  rcases h.gap hv hx' hy' hp ht with ⟨h₁,h₂,h₃,hs,h₄⟩|⟨h₁,h₂,h₃,hs,h₄⟩
  · exact visit_rim_bin hu (hx.mem i hi.le) (hy.mem l hl.le) (hx.mem _ hi) h₁ h₂
      (Or.inr hs) ha hc hb (visit_interleave_small h₁ h₂ h₃ h₄ hx' hy' h₀).1
  rw [visit_fee_symm] at h₀
  exact visit_rim_bin hu (hx.mem i hi.le) (hy.mem _ hl) (hx.mem _ hi) h₂ h₃
    (Or.inl hs) ha hd hb (visit_interleave_small h₁ h₂ h₃ h₄ hy' hx' h₀).2

end OracleCount.GridCone
