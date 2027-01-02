module

public import PseudoRegular.FixedExpect
public import PseudoRegular.ThinWhole
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d N : ℝ}

open PriceLimit

variable {m : ℕ}

theorem fixedSet_compact (h : IsBrownianReal W P) (x : ℝ) (hN : 0 < N) :
    ∀ᵐ ω ∂P, IsCompact (levelSet W (x,ω) N) := by
  simpa only [levelBlock_zero] using fixedBlock_compact h x 0 hN

theorem fixedSet_integrable (h : IsBrownianReal W P) (r : Bool) (x : ℝ) (hN : 0 < N) :
    Integrable (fun ω => thinCost r 1 (levelSet W (x,ω) N)) P := by
  simpa only [levelBlock_zero] using fixedBlock_cost_integrable h r x 0 hN

theorem fixedSet_tile (h : IsBrownianReal W P) (r : Bool) (x : ℝ) (hd : 0 < d) (hm : 0 < m) :
    ∀ᵐ ω ∂P, let Z := levelSet W (x,ω) (m*d)
      let V := ∑ i ∈ Finset.range m, thinVisit (levelBlock W (x,ω) (i*d) d)
      thinCost r 1 Z ≤ (d^3/12+2)*V ∧
        |thinCost r 1 Z - (∑ i ∈ Finset.range m, thinCost r 1 (levelBlock W (x,ω) (i*d) d))|
          ≤ 7*V := by
  filter_upwards [fixedSet_compact h x (show 0 < m*d by positivity)] with ω hv
  have he : levelSet W (x,ω) (m*d) ∩ Icc 0 (0+m*d) = levelSet W (x,ω) (m*d) := by
    rw [zero_add]
    exact inter_eq_left.mpr fun _ h => h.1
  have hm' (f : Set ℝ → ℝ) :
      (∑ i ∈ Finset.range m, f (thinTile (levelSet W (x,ω) (m*d)) 0 d i)) =
      ∑ i ∈ Finset.range m, f (levelBlock W (x,ω) (i*d) d) :=
    Finset.sum_congr rfl fun i hi => congrArg f (levelSet_tile W (x,ω) hd.le (Finset.mem_range.mp hi))
  have hc : IsCompact (levelSet W (x,ω) (m*d) ∩ Icc 0 (0+m*d)) := by rwa [he]
  have h1 := thinCost_tile_visit r zero_le_one 0 hd.le m hc
  have h2 := thinCost_tile_abs r zero_le_one 0 hd.le m hc
  rw [he,mul_one,hm' thinVisit] at h1
  rw [he,mul_one,hm' (thinCost r 1),hm' thinVisit] at h2
  exact ⟨h1,h2⟩

/-- A unit-cell covering bounds the local mean by a Gaussian envelope,
uniformly over integer horizons and either pricing rule. -/
theorem thinMean_le (r : Bool) (hm : 0 < m) (x : ℝ) :
    thinMean r m x ≤ 12*exp (-x^2/2) := by
  have h := canonical_brownian
  let W := fun t u => DyadicPath.path u t
  have hm' : 0 < (m:ℝ) := by positivity
  let y := √m*x
  let v (i : ℕ) ω := thinVisit (levelBlock W (√1*y,ω) (i*1) 1)
  have hi : ∀ i ∈ Finset.range m, Integrable (v i) preLaw :=
    fun i _ => fixedBlock_visit_integrable h _ _ one_pos
  have ht := fixedSet_tile h r (√1*y) one_pos hm
  have hs := integral_mono_ae (fixedSet_integrable h r (√1*y) (show 0 < (m:ℝ)*1 by positivity))
    ((integrable_finsetSum _ hi).const_mul (1^3/12+2)) (ht.mono fun _ hv => hv.1)
  rw [integral_const_mul] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_left (fixedVisit_sum h one_pos m y) (by norm_num))
  rw [show y^2/(2*m) = x^2/2 by unfold y; rw [mul_pow,sq_sqrt hm'.le]; field_simp,
    Real.sqrt_one,one_mul,mul_one,fixedSet_mean h r hm' x] at hu
  rw [neg_div]
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr hm')
  nlinarith only [hu,mul_nonneg (Real.sqrt_nonneg (m:ℝ)) (exp_nonneg (-(x^2/2)))]

theorem thinMean_integrable (r : Bool) (hm : 0 < m) : Integrable (thinMean r m) := by
  have hm' : 0 < (m:ℝ) := by positivity
  refine (gauss_exp_integrable.const_mul 12).mono' (thinMean_meas r hm').aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (thinMean_nonneg r hm' x)]
  exact thinMean_le r hm x

/-- Markov averaging over m independent-increment blocks, with the
cost of cuts charged only when the corresponding block is visited. -/
theorem thinMean_tile (r : Bool) (hm : 0 < m) (hd : 0 < d) (x : ℝ) :
    |√(m*d)*thinMean r (m*d) x - √d * ∑ i ∈ Finset.range m,
      ∫ z, thinMean r d (√m*x+√i*z) ∂gaussianReal 0 1| ≤ 28*√m := by
  have h := canonical_brownian
  let W := fun t u => DyadicPath.path u t
  let y := √m*x
  let f (i : ℕ) ω := thinCost r 1 (levelBlock W (√d*y,ω) (i*d) d)
  let g (i : ℕ) ω := thinVisit (levelBlock W (√d*y,ω) (i*d) d)
  have hf : ∀ i ∈ Finset.range m, Integrable (f i) preLaw :=
    fun _ _ => fixedBlock_cost_integrable h r _ _ hd
  have hg : ∀ i ∈ Finset.range m, Integrable (g i) preLaw :=
    fun _ _ => fixedBlock_visit_integrable h _ _ hd
  have hN : 0 < m*d := by positivity
  have he : √(m*d)*x = √d*y := by unfold y; rw [sqrt_mul (Nat.cast_nonneg m)]; ring
  have he' : (∫ ω, ∑ i ∈ Finset.range m, f i ω ∂preLaw) =
      √d * ∑ i ∈ Finset.range m, ∫ z, thinMean r d (√m*x+√i*z) ∂gaussianReal 0 1 := by
    rw [integral_finsetSum _ hf,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => fixedBlock_mean h r hd i y
  rw [← fixedSet_mean h r hN x,he,← he',
    ← integral_sub (fixedSet_integrable h r _ hN) (integrable_finsetSum _ hf),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_finsetSum _ hg).const_mul 7) ?_).trans ?_
  · filter_upwards [fixedSet_tile h r (√d*y) hd hm] with ω hω
    rw [Real.norm_eq_abs]
    exact hω.2
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (fixedVisit_sum h hd m y) (by norm_num : (0:ℝ) ≤ 7)).trans ?_
  have hb : exp (-(y^2/(2*m))) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    _ ≤ 7*(4*√m*1) := by gcongr
    _ = _ := by ring

end OracleCount.PseudoRegular
