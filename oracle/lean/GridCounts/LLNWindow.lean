module
public import GridCounts.GMomentDrift
public import GridCounts.TieCoupling
import Mathlib.Tactic

/-! # The window statistic with a random slope

For oracle/notes/ratio-one-general.md §5, Step 4. The lattice size,
endpoints and center may differ between windows. Joint measurability
allows reuse of the sample in the slope and the random path.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

/-- A nonempty physical window on the grid of spacing 1/(TΛ). -/
structure CountWindow (T Λ R : ℝ) where
  k : ℕ
  l : ℝ
  r : ℝ
  x : ℝ
  t : Fin (k+1) → Icc l r
  pos : 0 < k
  grid : WindowGrid T Λ x R t

namespace CountWindow

variable {T Λ R : ℝ} (w : CountWindow T Λ R) {f : ℝ → ℝ}

abbrev Path := WindowPath w.l w.r

def count (f : ℝ → ℝ) (β : ℝ) (z : w.Path × ℝ) : ℝ :=
  gaussBins Λ z.2 (β*Λ^(-(6:ℝ)/5)) (driftPath f T w.x z.2 w.t z.1)

theorem count_nonneg (f : ℝ → ℝ) (β : ℝ) (z : w.Path × ℝ) :
    0 ≤ w.count f β z := gaussBins_nonneg w.grid.mesh _ _ _

theorem count_le (hΛ : 1 ≤ Λ) (f : ℝ → ℝ) (β : ℝ) (z : w.Path × ℝ) :
    w.count f β z ≤ 2*R*Λ :=
  (w.grid.bin_bound w.pos hΛ _ _ _).trans w.grid.size

theorem near (u : ℝ) (hu : u ∈ Ico w.l w.r) : |w.x-u| ≤ R/T :=
  abs_le.mpr ⟨by linarith [w.grid.upper,hu.2],by linarith [w.grid.lower,hu.1]⟩

private theorem drift_meas (hf : ContinuousOn f (Icc 0 1)) :
    Measurable fun z : w.Path × ℝ => driftPath f T w.x z.2 w.t z.1 := by
  apply measurable_pi_iff.mpr
  intro i
  let b := (w.t i).val
  have hi := (hf.mono (Icc_subset_Icc w.grid.left
    ((w.t i).property.2.trans w.grid.right))).intervalIntegrable_of_Icc (w.t i).property.1
    (μ := volume)
  have he (s : ℝ) : cellDrift f T w.x s w.l b =
      T^2 * ((∫ u in w.l..b, f u) - ((∫ _ in w.l..b, f w.x) +
        s * ∫ u in w.l..b, u-w.x)) := by
    unfold cellDrift stepLine
    rw [intervalIntegral.integral_sub hi
        ((by fun_prop : Continuous fun u => f w.x + s*(u-w.x)).intervalIntegrable _ _),
      intervalIntegral.integral_add (intervalIntegrable_const)
        ((by fun_prop : Continuous fun u => s*(u-w.x)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  simp only [driftPath,← show b = (w.t i).val from rfl,he]
  exact Continuous.measurable (by fun_prop)

theorem measurable_count (hf : ContinuousOn f (Icc 0 1)) (β : ℝ) :
    Measurable (w.count f β) := by
  obtain ⟨ha,hb,hab,hs⟩ := grid_sites w.pos w.grid.mesh
  let F := fun z : w.Path × ℝ => fee (readGrid Λ (driftPath f T w.x z.2 w.t z.1))
    (fun u => z.2*u) (β*Λ^(-(6:ℝ)/5))
  have hm (a b : ℝ) : Measurable fun z => F z a b := by
    have h := w.drift_meas hf
    simp only [F,fee,energy,linear_bias,readGrid]
    fun_prop
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (measurable_leastBins (F := F) hm (countable_range _) ha hb hab hs)).div_const _

/-- The mean in the centering and the moments used to control it are
exactly the corresponding independent increment integrals. -/
theorem integral_count_pow {P : Measure w.Path} [IsProbabilityMeasure P]
    (hP : WindowGaussian f w.l w.r T P) (hf : H1Density f) (s β : ℝ) (j : ℕ) :
    (∫ v, w.count f β (v,s) ^ j ∂P) =
      binMoment ((normalProduct (gridDrift f T w.x s w.t) (gridVariance f T w.t)).map gridPath)
        Λ s (β*Λ^(-(6:ℝ)/5)) j := by
  rw [binMoment,← hP.drift_law hf w.grid s,integral_map
    (measurable_driftPath ..).aemeasurable
    (((measurable_gaussBins w.pos w.grid.mesh s _).pow_const j).aestronglyMeasurable)]
  rfl

end CountWindow
end OracleCount.GridCone
