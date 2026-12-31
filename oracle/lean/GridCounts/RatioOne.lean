module
public import GridCounts.RatioClose
public import GridCounts.ReflectedExample
public import GridCounts.PowerGrid
import Mathlib.Tactic

/-! # Ratio one for the reflected Gaussian pilot

For oracle/notes/ratio-one-general.md §1, Theorem 1 and the first row
of the polynomial grid table. The probability is for the existence of
any pair of disagreeing minimizers on the same sample.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope
open SharpRisk

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}
  {a : ℝ} {L : ℝ≥0} {G : ℕ → ℕ}

theorem ratio_sample_regime
    (hg : Tendsto (fun n => (G n:ℝ)/cubeTime n) atTop atTop) (ha : a < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, (G n:ℝ) ≤ (n:ℝ)^a) :
    SampleRegime cubeTime (fun n => G n) := by
  have hu : ∀ᶠ n in atTop, 0 ≤ (G n:ℝ) ∧ (G n:ℝ) ≤ (n:ℝ)^a :=
    hG.mono fun _ h => ⟨Nat.cast_nonneg _,h⟩
  apply tie_regime hg
  simpa only [cubeTime,mul_div_assoc] using
    (osc_grid_scale hu (q := 17/5) (by norm_num) (by linarith) (by linarith)).2.1

/-- For every tolerance, the probability that some pair of occupied counts
has pilot/oracle ratio outside that tolerance of one tends to zero. -/
theorem reflected_ratio_one (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : Tendsto (fun n => (G n:ℝ)/cubeTime n) atTop atTop)
    (ha : a < 22/51) (hG : ∀ᶠ n : ℕ in atTop, (G n:ℝ) ≤ (n:ℝ)^a) :
    RatioOne f (fun n => kernelPilot (b n)) G := by
  have hr := ratio_sample_regime hg ha hG
  exact (reflected_count_close hf hp hl hb hr ha hG).ratioOne
    (smooth_h1_density hf fun x hx => (hp x hx).le) hp hne hr ha hG

omit [IsProbabilityMeasure (densLaw f)] in
theorem reflected_ratio_measurable (hf : ContinuousOn f (Icc 0 1)) {n : ℕ}
    (k : ℕ) (b ε : ℝ) :
    MeasurableSet {X : Fin n → ℝ | ∃ B D, GridFit f X k B ∧ GridFit (kernelPilot b X) X k D ∧
      ε < |(occupied X D:ℝ) / occupied X B - 1|} :=
  measurableSet_ratio_bad hf (measurable_kernelPilot b) k ε

/-- The density 2/3 + x² meets the hypotheses on every indicated integer grid. -/
theorem quadratic_ratio_one (ha : 1/3 < a) (hu : a < 22/51) :
    RatioOne quadraticDensity (fun n => kernelPilot (fifthBandwidth n))
      (fun n => ⌊(n:ℝ)^a⌋₊) :=
  reflected_ratio_one quadratic_smooth quadratic_positive
    ⟨0,⟨le_rfl,zero_le_one⟩,by norm_num [quadraticDensity]⟩
    quadratic_slope_lipschitz fifth_range (power_sample_regime ha (by linarith)).fine hu
    (Eventually.of_forall fun n => (floorPowerGrid_le a n).2)

theorem quadratic_ratio_five_twelfths :
    RatioOne quadraticDensity (fun n => kernelPilot (fifthBandwidth n))
      (fun n => ⌊(n:ℝ)^((5:ℝ)/12)⌋₊) :=
  quadratic_ratio_one (by norm_num) (by norm_num)

end OracleCount.GridCone
