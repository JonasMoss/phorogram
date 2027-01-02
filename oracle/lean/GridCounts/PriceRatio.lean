module
public import GridCounts.PriceRegime
public import GridCounts.PriceSpreadLimit
import Mathlib.Tactic

/-! # Theorem 2 conditional on the lattice hypothesis (J)

For oracle/notes/ratio-one-general.md §§1 and 5. On the larger polynomial
grid range the same-sample reflected Gaussian pilot recovers the occupied
count to first order, uniformly over all tied pairs of minimizers.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}
  {a : ℝ} {L : ℝ≥0} {G : ℕ → ℕ}

/-- The sole open hypothesis is the successive small-price, small-mesh
bound on the stationary intensity in (J). -/
theorem reflected_ratio_two (hj : NoJump) (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : Tendsto (fun n => (G n:ℝ)/cubeTime n) atTop atTop)
    (ha : a < 7/11) (hG : ∀ᶠ n : ℕ in atTop, (G n:ℝ) ≤ (n:ℝ)^a) :
    RatioOne f (fun n => kernelPilot (b n)) G :=
  ratio_of_spread hf hp hne hl hb hg ha hG (price_spread hj hf hp hg)

/-- The quadratic density, including grids beyond the near-tie range. -/
theorem quadratic_ratio_two (hj : NoJump) (ha : 1/3 < a) (hu : a < 7/11) :
    RatioOne quadraticDensity (fun n => kernelPilot (fifthBandwidth n))
      (fun n => ⌊(n:ℝ)^a⌋₊) :=
  reflected_ratio_two hj quadratic_smooth quadratic_positive
    ⟨0,⟨le_rfl,zero_le_one⟩,by norm_num [quadraticDensity]⟩
    quadratic_slope_lipschitz fifth_range (power_sample_regime ha (by linarith)).fine hu
    (Eventually.of_forall fun n => (floorPowerGrid_le a n).2)

theorem quadratic_ratio_three_fifths (hj : NoJump) :
    RatioOne quadraticDensity (fun n => kernelPilot (fifthBandwidth n))
      (fun n => ⌊(n:ℝ)^((3:ℝ)/5)⌋₊) :=
  quadratic_ratio_two hj (by norm_num) (by norm_num)

end OracleCount.GridCone
