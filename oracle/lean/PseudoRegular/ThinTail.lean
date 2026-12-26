module

public import PseudoRegular.ThinWhole
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d t N : ℝ}

omit [MeasurableSpace Ω] in
theorem levelSet_union (W : ℝ≥0 → Ω → ℝ) (v : ℝ × Ω)
    (ha : 0 ≤ a) (hd : 0 ≤ d) :
    levelSet W v (a+d) = levelSet W v a ∪ levelBlock W v a d := by
  ext t
  simp only [levelSet,levelBlock,mem_ofPred_eq,mem_union]
  rw [← or_and_right,← mem_union,Icc_union_Icc_eq_Icc ha (le_add_of_nonneg_right hd)]

theorem thinCost_levelSet_tail (h : IsBrownianReal W P) (r : Bool) (ha : 0 < a) (hd : 0 < d) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P,
      |thinCost r 1 (levelSet W v (a+d)) - thinCost r 1 (levelSet W v a)| ≤
        (d^3/12+8) * thinVisit (levelBlock W v a d) := by
  filter_upwards [levelSet_compact h ha,levelBlock_compact h a hd] with v hA hD
  have hs := thinCost_cut_visit r zero_le_one hA hD fun _ hx _ hy => hx.1.2.trans hy.1.1
  have hu := thinCost_le_visit r zero_le_one hD (t := a) (d := d) (fun _ ht => ht.1)
  have hl := thinCost_nonneg (r := r) zero_le_one hD
  have hv := thinVisit_nonneg (levelBlock W v a d)
  have hp := mul_nonneg (pow_nonneg hd.le 3) hv
  rw [levelSet_union W v ha.le hd.le,abs_le]
  constructor <;> linarith only [hs.1,hs.2,hl,hu,hv,hp]

theorem thinRate_tail (h : IsBrownianReal W P) (r : Bool) (ha : 0 < a) (hd : 0 ≤ d) :
    |(a+d)*thinRate W P r (a+d) - a*thinRate W P r a| ≤
      (d^3/12+8)*(visitBound W P*√d) := by
  rcases hd.eq_or_lt with rfl|hd
  · simp
  have ht := add_pos ha hd
  rw [← thinCost_levelSet_integral W P r ht, ← thinCost_levelSet_integral W P r ha,
    ← integral_sub (thinCost_levelSet_integrable h r ht) (thinCost_levelSet_integrable h r ha),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((thinVisit_levelBlock_integrable h ha.le hd).const_mul (d^3/12+8)) ?_).trans ?_
  · filter_upwards [thinCost_levelSet_tail h r ha hd] with v hv
    rw [Real.norm_eq_abs]
    exact hv
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (thinVisit_levelBlock_integral h ha.le hd) (by positivity)

end OracleCount.PseudoRegular
