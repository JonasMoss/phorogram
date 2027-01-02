module
public import GridCounts.StableRunWidth
public import GridCounts.StableRun
public import GridCounts.StableOverlap
public import GridCounts.StableVariation
import Mathlib.Tactic

/-! # Slope comparison through zero-price pruning

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A common large turn and a bound on the sum of truncated widths
control both the pruning error and the variation between pruned paths.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u T γ η : ℝ} {k : ℕ} {p : Path × Path} {x y : ℕ → ℝ} {j m i n : ℕ}

theorem turnNear.pruned_slope (hy : turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) y m)
    (hx : turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) x j)
    (hbest : BestPath (y '' Iic m) (fee (linePath p) id 0) x j)
    (hu : 0 < u) (hg : 0 ≤ γ) (hs : √(γ/u) ≤ T) (ht : commonTurns k u T γ p)
    (hη : T ≤ η) (hw : 2*(∑ i ∈ Finset.range m, min (6*T) (y (i+1)-y i)) ≤ η) (hn : n < m) :
    ∃ i < j, x i ≤ y n ∧ y (n+1) ≤ x (i+1) ∧
      |edgeSlope (linePath p) (y n) (y (n+1)) - edgeSlope (linePath p) (x i) (x (i+1))| ≤ 2*η := by
  obtain ⟨i,hi,a,b,ha,hb,hm,hl,hr⟩ := hx.1.coarse_cover hy.1 hbest.mem hn
  refine ⟨i,hi,hl.symm.trans_le (hy.1.mono.monotoneOn (ha.trans hn.le) hn.le ha),
    (hy.1.mono.monotoneOn hn hm hb).trans_eq hr,?_⟩
  rw [← hl,← hr]
  have hη₀ := ((sqrt_nonneg _).trans hs).trans hη
  by_cases hab : a+2 ≤ b
  · have hd := hy.run_width hx hbest hu hg hs ht hi hab hm hl hr
    have hcost := hy.chord_cost (sampleSites_finite _ _ _ hu) (by omega : a < b) hm
    have hu' (v) (hv : v < m) := lattice_sep 0 hu _ (hy.1.mem v hv.le)
      _ (hy.1.mem _ hv) (hy.1.inc v hv)
    refine (hy.1.run_slope hu hu' (Finset.mem_Ico.mpr ⟨ha,hb⟩) hm
      (hy.1.coarse_surplus hbest hi hm hl hr) hcost).trans ?_
    linarith only [hw,hd,hs,hη,hη₀]
  · rw [show a = n by omega, show b = n+1 by omega, sub_self,abs_zero]
    positivity

theorem commonTurns.slopes (ht : commonTurns k u T γ p)
    (hu : 0 < u) (hg : 0 ≤ γ) (hs : √(γ/u) ≤ T) (hT : 0 < T) (hη : T ≤ η)
    (hw : ∀ ⦃z : ℕ → ℝ⦄ ⦃v : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) z v →
      2*(∑ i ∈ Finset.range v, min (6*T) (z (i+1)-z i)) ≤ η)
    (hx : turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) x j)
    (hy : turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) y m)
    (hi : i < j) (hn : n < m) (hl : x i < y (n+1)) (hr : y n < x (i+1)) :
    |edgeSlope (linePath p) (x i) (x (i+1)) - edgeSlope (linePath p) (y n) (y (n+1))| ≤ 6*η := by
  have ht' {z w : ℕ → ℝ} {v l : ℕ} {A : Set ℝ}
      (hz : turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) z v)
      (hb : BestPath A (fee (linePath p) id 0) z v)
      (hw' : turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) w l) :
      missedTurn (linePath p) z v w l ≤ η := by
    refine le_trans (hb.missedTurn_le (by positivity : 0 < 6*T) ?_) (hw hz)
    intro t ht₁
    obtain ⟨_,ht₂,hm⟩ := Finset.mem_filter.mp ht₁
    exact le_trans (le_of_not_ge fun hh => hm (ht hz hw' t ht₂ hh)) (by linarith)
  obtain ⟨z,v,hz,hb,_⟩ := hx.prune_zero
  obtain ⟨w,l,hw',hc,_⟩ := hy.prune_zero
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := hx.pruned_slope hz hb hu hg hs ht hη (hw hx) hi
  obtain ⟨b,hb',h₄,h₅,h₆⟩ := hy.pruned_slope hw' hc hu hg hs ht hη (hw hy) hn
  have h₇ := hz.1.missedTurn_overlap hw'.1 ha hb' (h₁.trans_lt (hl.trans_le h₅))
    (h₄.trans_lt (hr.trans_le h₂)) (linePath p)
  rw [abs_sub_comm] at h₆
  refine (abs_sub_le _ (edgeSlope (linePath p) (z a) (z (a+1))) _).trans
    ((add_le_add h₃ ((abs_sub_le _ (edgeSlope (linePath p) (w b) (w (b+1))) _).trans
      (add_le_add h₇ h₆))).trans ?_)
  linarith only [ht' hz hb hw',ht' hw' hc hz]

end OracleCount.GridCone
