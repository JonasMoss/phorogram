module

public import PseudoRegular.ThinIntegral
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
theorem levelSet_tile (W : ℝ≥0 → Ω → ℝ) (v : ℝ × Ω) (hd : 0 ≤ d) {m i : ℕ} (hi : i < m) :
    thinTile (levelSet W v (m*d)) 0 d i = levelBlock W v (i*d) d := by
  unfold thinTile
  rw [zero_add]
  refine levelSet_restrict W v (by positivity) ?_
  simpa only [add_mul,one_mul] using
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ)+1 ≤ m) hd)

theorem thinCost_levelSet_tile (h : IsBrownianReal W P) (r : Bool) (hd : 0 < d)
    {m : ℕ} (hm : 0 < m) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P,
      |thinCost r 1 (levelSet W v (m*d)) -
        (∑ i ∈ Finset.range m, thinCost r 1 (levelBlock W v (i*d) d))|
      ≤ 7 * ∑ i ∈ Finset.range m, thinVisit (levelBlock W v (i*d) d) := by
  filter_upwards [levelSet_compact h (show 0 < m*d by positivity)] with v hv
  have he : levelSet W v (m*d) ∩ Icc 0 (0+m*d) = levelSet W v (m*d) := by
    rw [zero_add]
    exact inter_eq_left.mpr fun _ h => h.1
  have ht := thinCost_tile_abs r zero_le_one 0 hd.le m
    (Z := levelSet W v (m*d)) (by rwa [he])
  rw [he,mul_one] at ht
  have hm' (f : Set ℝ → ℝ) :
      (∑ i ∈ Finset.range m, f (thinTile (levelSet W v (m*d)) 0 d i)) =
      ∑ i ∈ Finset.range m, f (levelBlock W v (i*d) d) :=
    Finset.sum_congr rfl fun i hi => congrArg f (levelSet_tile W v hd.le (Finset.mem_range.mp hi))
  rwa [hm' (thinCost r 1),hm' thinVisit] at ht

theorem thinRate_multiple (h : IsBrownianReal W P) (r : Bool) (hd : 0 < d)
    {m : ℕ} (hm : 0 < m) :
    |(m*d)*thinRate W P r (m*d) - m*(d*thinRate W P r d)|
      ≤ 7 * (m * (visitBound W P * √d)) := by
  let f := fun (i : ℕ) (v : ℝ × Ω) => thinCost r 1 (levelBlock W v (i*d) d)
  let g := fun (i : ℕ) (v : ℝ × Ω) => thinVisit (levelBlock W v (i*d) d)
  have hf : ∀ i ∈ Finset.range m, Integrable (f i) (volume.prod P) :=
    fun i _ => thinCost_levelBlock_integrable h r (by positivity) hd
  have hg : ∀ i ∈ Finset.range m, Integrable (g i) (volume.prod P) :=
    fun i _ => thinVisit_levelBlock_integrable h (by positivity) hd
  have hid (i : ℕ) : (∫ v, f i v ∂volume.prod P) = d*thinRate W P r d :=
    thinCost_levelBlock_shift h r (by positivity) hd
  have hmd : 0 < m*d := by positivity
  have hv : (∫ v, ∑ i ∈ Finset.range m, f i v ∂volume.prod P) = m*(d*thinRate W P r d) := by
    rw [integral_finsetSum _ hf]
    simp [hid]
  have hc : (∫ v, ∑ i ∈ Finset.range m, g i v ∂volume.prod P) ≤ m*(visitBound W P * √d) := by
    rw [integral_finsetSum _ hg]
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range m) =>
      thinVisit_levelBlock_integral h (show 0 ≤ i*d by positivity) hd)).trans ?_
    simp
  rw [← thinCost_levelSet_integral W P r hmd, ← hv,
    ← integral_sub (thinCost_levelSet_integrable h r hmd) (integrable_finsetSum _ hf),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_finsetSum _ hg).const_mul 7) ?_).trans ?_
  · filter_upwards [thinCost_levelSet_tile h r hd hm] with v hv
    rw [Real.norm_eq_abs]
    exact hv
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end OracleCount.PseudoRegular
