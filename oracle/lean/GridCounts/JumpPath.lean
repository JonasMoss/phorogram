module
public import GridCounts.JumpTie
public import GridCounts.PriceBins
public import GridCounts.GaussPrice
import Mathlib.Tactic

/-! # Comparing finite fits at opposite prices

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
A disputed site with two short neighbors must be near a tie at zero price.
Pay for all remaining sites using the total length of the paths.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ} {l r d v ε : ℝ}

theorem Route.longBins_width (hx : Route S l r x j) (hd : 0 < d) :
    ((longBins x j d).card : ℝ) ≤ (r-l)/d := by
  apply (le_div_iff₀ hd).mpr
  calc
    _ = ∑ _i ∈ longBins x j d, d := by simp
    _ ≤ ∑ i ∈ longBins x j d, (x (i+1) - x i) :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ Finset.range j, (x (i+1) - x i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i hi _ => sub_nonneg.mpr (hx.inc i (Finset.mem_range.mp hi)).le
    _ = _ := by rw [Finset.sum_range_sub,hx.left,hx.right]

theorem jump_path (hs : (S ∩ Icc l r).Finite) (hv : 0 ≤ v) (he : j*v ≤ ε)
    (hx : BestPath S (fee W id (-v)) x j) (hy : BestPath S (fee W id v) y m)
    (hxl : x 0 = l) (hxr : x j = r) (hyl : y 0 = l) (hyr : y m = r) (hd : 0 < d) :
    |(j:ℝ)-m| ≤ (tieSites hs d ε (fee W id 0)).card + 4*((r-l)/d) := by
  have ha := hx.route hxl hxr
  have hc := hy.route hyl hyr
  let b := pathCost (fee W id 0) x 0 j - j*v
  have hm : ∀ z i, Route S l r z i → b ≤ pathCost (fee W id 0) z 0 i := by
    intro z i hz
    have h := hx.best z i (hz.left.trans hxl.symm) (hz.right.trans hxr.symm) hz.mem hz.inc
    rw [fee_path_price,fee_path_price _ _ (-v)] at h
    unfold b
    linarith only [h,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hv]
  have hu : pathCost (fee W id 0) x 0 j ≤ b + 2*ε := by
    unfold b
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hv]
  have ht : pathCost (fee W id 0) y 0 m ≤ b + 2*ε := by
    have h := hy.best x j (hxl.trans hyl.symm) (hxr.trans hyr.symm) hx.mem hx.inc
    rw [fee_path_price,fee_path_price _ _ v] at h
    unfold b
    linarith only [h,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hv]
  refine (tie_count (N := tieSites hs d ε (fee W id 0)) (d := d) hx hy
    (hxl.trans hyl.symm) (hxr.trans hyr.symm) ?_).trans ?_
  · intro p hp
    apply Finset.mem_filter.mpr
    rcases hp with ⟨hp,hn⟩ | ⟨hp,hn⟩
    · exact ⟨hs.mem_toFinset.mpr (inter_subset_inter_right _ Ioo_subset_Icc_self
        (ha.interior hp)),site_tie_of_gap hs ha hc hp hn hm hu ht⟩
    · exact ⟨hs.mem_toFinset.mpr (inter_subset_inter_right _ Ioo_subset_Icc_self
        (hc.interior hp)),site_tie_of_gap hs hc ha hp hn hm ht hu⟩
  · linarith only [ha.longBins_width hd,hc.longBins_width hd]

end OracleCount.GridCone
