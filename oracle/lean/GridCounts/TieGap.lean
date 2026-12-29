module
public import GridCounts.TieMinimum
public import GridCounts.TieCount
public import GridCounts.CostWindow
import Mathlib.Tactic

/-! # The near tie at a disputed knot

For oracle/notes/ratio-one-general.md, §5, Step 3a(b).
The tolerance ε is deterministic. Neither problem A nor the random
factor K occurs in the set of sites used to count near ties.
-/

open Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r p d ε : ℝ} {x y : ℕ → ℝ} {j k : ℕ}
  {F : ℝ → ℝ → ℝ}

private theorem route_interval {P : (ℕ → ℝ) → ℕ → Prop}
    (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j) (hp : P x j)
    {b : ℝ} (hmin : ∀ z m, Route S l r z m → b ≤ pathCost F z 0 m)
    (hgap : pathCost F x 0 j ≤ b + 2*ε) :
    sInf (routeCosts S l r P F) ∈ Icc b (b+2*ε) := by
  have hv := hx.minimum hp hs F
  obtain ⟨z,m,hz,_,he⟩ := mem_routeCosts.mp hv.1
  exact ⟨(hmin z m hz).trans_eq he,
    (hv.2 (mem_routeCosts.mpr ⟨x,j,hx,hp,rfl⟩)).trans hgap⟩

theorem site_tie_of_gap (hs : (S ∩ Icc l r).Finite)
    (hx : Route S l r x j) (hy : Route S l r y k)
    (hp : ShortAt x j p d) (ha : ¬ UsesSite y k p)
    {b : ℝ} (hmin : ∀ z m, Route S l r z m → b ≤ pathCost F z 0 m)
    (hu : pathCost F x 0 j ≤ b + 2*ε) (hv : pathCost F y 0 k ≤ b + 2*ε) :
    SiteTie S l r p d ε F := by
  refine ⟨⟨_,x,j,hx,hp,rfl⟩,⟨_,y,k,hy,ha,rfl⟩,?_⟩
  obtain ⟨h₁,h₂⟩ := route_interval (P := through p d) hs hx hp hmin hu
  obtain ⟨h₃,h₄⟩ := route_interval (P := avoiding p) hs hy ha hmin hv
  rw [abs_sub_le_iff]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

/-- Site test in units of n times integrated loss. -/
def tieFee (n : ℕ) (N q : ℝ → ℝ) (u v : ℝ) := (n:ℝ)*histogramFee N q 0 u v

variable {n : ℕ} {a T G β₀ H K u ω : ℝ} {M N g q : ℝ → ℝ}

theorem tieFee_cost (n : ℕ) (N q : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :
    pathCost (tieFee n N q) x 0 j = (n:ℝ)*pathCost (histogramFee N q 0) x 0 j := by
  simp only [pathCost,tieFee,Finset.mul_sum]

theorem BestPath.tie_min (hx : BestPath S (histogramFee M g 0) x j)
    (hl : x 0 = l) (hr : x j = r) (n : ℕ) (y : ℕ → ℝ) (k : ℕ) (hy : Route S l r y k) :
    pathCost (tieFee n M g) x 0 j ≤ pathCost (tieFee n M g) y 0 k := by
  rw [tieFee_cost,tieFee_cost]
  exact mul_le_mul_of_nonneg_left
    (hx.best y k (hy.left.trans hl.symm) (hy.right.trans hr.symm) hy.mem hy.inc) (by positivity)

theorem StepWindow.zero_gaps (hw : StepWindow n T G a l r β₀ H K u ω M N g q)
    (hb : 0 ≤ β₀) (he : H*K*stepRate (G/T) 0 u ω ≤ ε)
    (hx : BestPath (latticeSites a (1/G)) (histogramFee M g 0) x j)
    (hy : BestPath (latticeSites a (1/G)) (histogramFee N q 0) y k)
    (hxl : x 0 = l) (hxr : x j = r) (hyl : y 0 = l) (hyr : y k = r) :
    pathCost (tieFee n N q) x 0 j ≤ pathCost (tieFee n N q) y 0 k + 2*ε ∧
    pathCost (tieFee n M g) y 0 k ≤ pathCost (tieFee n M g) x 0 j + 2*ε := by
  have hz : |(0:ℝ)| ≤ β₀ := by rwa [abs_zero]
  have ha := (hw hz hxl hxr (.inl (by simpa [samplePrice] using hx))).2.trans he
  have hc := (hw hz hyl hyr (.inr (by simpa [samplePrice] using hy))).2.trans he
  have hu := hx.tie_min hxl hxr n y k (hy.route hyl hyr)
  have hv := hy.tie_min hyl hyr n x j (hx.route hxl hxr)
  have h₁ := (le_abs_self _).trans ha
  have h₂ := (neg_le_abs _).trans hc
  unfold stepGap at h₁ h₂
  simp only [tieFee_cost] at hu hv ⊢
  constructor <;> linarith only [hu,hv,h₁,h₂]

def tieSites (hs : (S ∩ Icc l r).Finite) (d ε : ℝ) (F : ℝ → ℝ → ℝ) :=
  hs.toFinset.filter fun p => SiteTie S l r p d ε F

theorem StepWindow.tie_count (hw : StepWindow n T G a l r β₀ H K u ω M N g q)
    (hs : (latticeSites a (1/G) ∩ Icc l r).Finite)
    (hb : 0 ≤ β₀) (he : H*K*stepRate (G/T) 0 u ω ≤ ε)
    (hx : BestPath (latticeSites a (1/G)) (histogramFee M g 0) x j)
    (hy : BestPath (latticeSites a (1/G)) (histogramFee N q 0) y k)
    (hxl : x 0 = l) (hxr : x j = r) (hyl : y 0 = l) (hyr : y k = r) (d : ℝ) :
    |(j:ℝ)-k| ≤ (tieSites hs d ε (tieFee n N q)).card +
      2 * (((longBins x j d).card:ℝ) + (longBins y k d).card) := by
  have ha := hx.route hxl hxr
  have hc := hy.route hyl hyr
  have hm := hy.tie_min hyl hyr n
  have hu := (hw.zero_gaps hb he hx hy hxl hxr hyl hyr).1
  have hv := (hm x j ha).trans hu
  refine OracleCount.GridCone.tie_count hx hy (hxl.trans hyl.symm) (hxr.trans hyr.symm) ?_
  intro p hp
  apply Finset.mem_filter.mpr
  rcases hp with ⟨hp,hn⟩ | ⟨hp,hn⟩
  · exact ⟨hs.mem_toFinset.mpr (inter_subset_inter_right _ Ioo_subset_Icc_self
      (ha.interior hp)),site_tie_of_gap hs ha hc hp hn hm hu hv⟩
  · exact ⟨hs.mem_toFinset.mpr (inter_subset_inter_right _ Ioo_subset_Icc_self
      (hc.interior hp)),site_tie_of_gap hs hc ha hp hn hm hv hu⟩

end OracleCount.GridCone
