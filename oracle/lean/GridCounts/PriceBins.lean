module
public import GridCounts.PricePsi
import Mathlib.Tactic

/-! # Counts on k consecutive Gaussian edges

For oracle/notes/ratio-one-general.md §3, (3.2). The finite problem
counts edges. Its stationary counterpart counts knots on the closed
interval, so its expectation involves k+1 sites.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def lineBins (k : ℕ) (u β : ℝ) (p : Path × Path) : ℕ :=
  leastBins (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) 0 (u*k)

def lineTotal (k : ℕ) (u β : ℝ) (p : Path × Path) : ℝ :=
  ((priceKnots 0 u β p ∩ Icc 0 (u*k)).ncard : ℝ)

variable {k : ℕ} {u : ℝ}

theorem lineBins_attained (hk : 0 < k) (hu : 0 < u) (β : ℝ) (p : Path × Path) :
    ∃ x, x 0 = 0 ∧ x (lineBins k u β p) = u*k ∧
      BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x (lineBins k u β p) :=
  leastBins_attained _ ⟨0,by simp⟩ ⟨k,by simp⟩ (by positivity) (sampleSites_finite _ _ _ hu)

theorem measurable_lineBins (hk : 0 < k) (hu : 0 < u) (β : ℝ) :
    Measurable (lineBins k u β) :=
  measurable_leastBins (fun _ _ => by unfold fee energy linePath; fun_prop)
    (countable_range _) ⟨0,by simp⟩ ⟨k,by simp⟩ (by positivity) (sampleSites_finite _ _ _ hu)

theorem integrable_lineBins (hk : 0 < k) (hu : 0 < u) (β : ℝ) :
    Integrable (fun p => (lineBins k u β p : ℝ)) lineLaw := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  refine (integrable_const (μ := lineLaw) (hs.toFinset.card:ℝ)).mono'
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_lineBins hk hu β)).aestronglyMeasurable (.of_forall fun p => ?_)
  obtain ⟨x,h0,hn,h⟩ := lineBins_attained hk hu β p
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr ((h.route h0 hn).length_le_card hs)

end OracleCount.GridCone
