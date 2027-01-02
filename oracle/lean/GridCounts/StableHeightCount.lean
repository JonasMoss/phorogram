module
public import GridCounts.StableHeight
public import GridCounts.StableHeightPack
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Counting knots close to the rival polygon

For oracle/notes/ratio-one-general.md §8, zero-price stability.
A near contact in the interior of a rival bin can be charged to
that bin's excess in proportion to the width preceding the knot,
truncated at a fixed length. Packing controls the total charge.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {W : ℝ → ℝ} {S : Set ℝ} {l r s γ : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem turnNear.height_inside (hy : turnNear S l r γ W y m) (hx : Route S l r x j)
    (hf : (S ∩ Icc l r).Finite) (hs : 0 < s) :
    ((heightInside W s x j y m).card:ℝ) * s * (s^2/8) ≤ γ := by
  have hl : l ∈ S := hy.1.left ▸ hy.1.mem 0 (Nat.zero_le _)
  refine (hx.height_charge hy.1 _ (fun n => edgeExcess S l (fee W id 0) (y n) (y (n+1)))
    (by positivity) ?_ ?_).trans ?_
  · intro n hn
    exact edgeExcess_nonneg hf hl (hy.1.site hn.le) (hy.1.site hn) (hy.1.inc n hn) _
  · intro i hi
    obtain ⟨hi',hw,n,hn,ha,hb,hd⟩ := Finset.mem_filter.mp hi
    have hij := Finset.mem_range.mp hi'
    refine ⟨by omega,hw,n,hn,ha,by linarith,?_⟩
    exact height_gain hs hf hl (hy.1.site hn.le) (hy.1.site hn) (hx.mem _ (by omega)) ha hb hd
  · rw [hy.1.edgeExcess_sum]
    exact sub_le_iff_le_add'.mpr hy.2

theorem turnNear.count_height (hy : turnNear S l r γ W y m) (hx : Route S l r x j)
    (hf : (S ∩ Icc l r).Finite) (hs : 0 < s) (hm : 0 < m) (d : ℝ) :
    (j:ℝ) - m ≤ (deleteExceptions W (2*s) d x j).card + 8*γ/s^3 +
      ((heightOff W (s^2/4) x j y m).card:ℝ) := by
  have hi : ((heightInside W s x j y m).card:ℝ) ≤ 8*γ/s^3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hy.height_inside hx hf hs]
  have hc := (Finset.card_le_card (hx.unmatched_height hy.1 hs W d)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
  have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
  push_cast at hc'
  exact (hx.count_unmatched hy.1 hm).trans (hc'.trans (by gcongr))

end OracleCount.GridCone
