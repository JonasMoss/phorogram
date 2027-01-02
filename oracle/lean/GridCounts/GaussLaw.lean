module
public import GridCounts.GaussProduct
public import GridCounts.PathIncrements

/-! # The product law of grid increments with deterministic drift

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2).
Each cell contributes the increment of the continuous Gaussian path
plus a prescribed drift. The grid may have repeated times.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {k : ℕ} {l r : ℝ}

def gridIncrements (t : Fin (k+1) → Icc l r) (m : Fin k → ℝ)
    (g : WindowPath l r) (i : Fin k) :=
  (g (t i.succ) - g (t i.castSucc)) + m i

@[fun_prop]
theorem measurable_gridIncrements (t : Fin (k+1) → Icc l r) (m : Fin k → ℝ) :
    Measurable (gridIncrements t m) :=
  Continuous.measurable (by unfold gridIncrements; fun_prop)

def gridVariance (f : ℝ → ℝ) (T : ℝ) (t : Fin (k+1) → Icc l r) (i : Fin k) :=
  (T * (densLaw f).real (Ico (t i.castSucc).val (t i.succ).val)).toNNReal

theorem WindowGaussian.grid_law {f : ℝ → ℝ} {T : ℝ} {G : Measure (WindowPath l r)}
    [IsProbabilityMeasure G] (h : WindowGaussian f l r T G)
    (hf : H1Density f) (hl : 0 ≤ l) (hr : r ≤ 1)
    {t : Fin (k+1) → Icc l r} (ht : Monotone t) (m : Fin k → ℝ) :
    HasLaw (gridIncrements t m) (normalProduct m (gridVariance f T t)) G := by
  have hi : iIndepFun (fun i g => gridIncrements t m g i) G :=
    (h.increments hf k t ht).comp (fun i x => x + m i) (by fun_prop)
  refine hi.hasLaw_pi (μ := fun i => gaussianReal (m i) (gridVariance f T t i)) ?_
  intro i
  simpa only [zero_add, gridIncrements, gridVariance] using gaussianReal_add_const
    (h.increment_law hf hl hr (ht (Fin.castSucc_le_succ i))) (m i)

end OracleCount.GridCone
