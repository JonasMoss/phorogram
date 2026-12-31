module
public import GridCounts.StableRunBin
public import GridCounts.StableRunTurn
public import GridCounts.StableAnchorCover
import Mathlib.Tactic

/-! # Widths of subdivided bins after pruning

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Inside a subdivided bin every edge meets a missed turn. The lower
bound on such turns makes every edge short, so truncating the widths
loses no length on this bin.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u T γ : ℝ} {k : ℕ} {p : Path × Path} {x y : ℕ → ℝ} {j m i a b : ℕ}

theorem turnNear.run_width (hy : turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) y m)
    (hx : turnNear (latticeSites 0 u) 0 (u*k) γ (linePath p) x j)
    (hbest : BestPath (y '' Iic m) (fee (linePath p) id 0) x j)
    (hu : 0 < u) (hg : 0 ≤ γ) (hs : √(γ/u) ≤ T) (ht : commonTurns k u T γ p)
    (hi : i < j) (hab : a+2 ≤ b) (hb : b ≤ m) (hl : y a = x i) (hr : y b = x (i+1)) :
    y b - y a ≤ ∑ n ∈ Finset.range m, min (6*T) (y (n+1)-y n) := by
  have hw (n) (hn : n < m) := lattice_sep 0 hu _ (hy.1.mem n hn.le)
    _ (hy.1.mem _ hn) (hy.1.inc n hn)
  have hcost := hy.chord_cost (sampleSites_finite _ _ _ hu) (by omega : a < b) hb
  have he := hy.1.coarse_surplus hbest hi hb hl hr
  have h₂ (n : ℕ) (ha : a ≤ n) (hd : n+2 ≤ b) : y (n+2) - y n ≤ 6*T := by
    have hm := hx.1.coarse_interior hy.1 hi hb hl hr (n:=n+1) (by omega) (by omega)
    have h₁ : |edgeTurn (linePath p) (y n) (y (n+1)) (y (n+2))| < T :=
      lt_of_not_ge fun h => hm (ht hy hx n (hd.trans hb) h)
    linarith only [hy.1.run_turn hu hw ha hd hb he hg hcost,h₁,hs]
  rw [← Finset.sum_Ico_sub y (by omega : a ≤ b)]
  refine le_trans (b := ∑ n ∈ Finset.Ico a b, min (6*T) (y (n+1)-y n)) ?_ ?_
  · refine Finset.sum_le_sum fun n hn => le_min ?_ le_rfl
    obtain ⟨ha,hd⟩ := Finset.mem_Ico.mp hn
    by_cases h : n+2 ≤ b
    · exact (sub_le_sub_right (hy.1.inc (n+1) (h.trans hb)).le _).trans (h₂ n ha h)
    obtain ⟨v,rfl⟩ : ∃ v, n = v+1 := ⟨n-1,by omega⟩
    exact (sub_le_sub_left (hy.1.inc v (by omega)).le _).trans (h₂ v (by omega) hd)
  · refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn => Finset.mem_range.mpr ((Finset.mem_Ico.mp hn).2.trans_le hb)) ?_
    exact fun n hn _ => le_min (mul_nonneg (by norm_num) ((sqrt_nonneg _).trans hs))
      (hu.le.trans (hw n (Finset.mem_range.mp hn)))

end OracleCount.GridCone
