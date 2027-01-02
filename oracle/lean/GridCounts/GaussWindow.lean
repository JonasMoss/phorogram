module
public import GridCounts.GaussError
public import GridCounts.GaussScale
import Mathlib.Tactic

/-! # Total variation on the knots of a Gaussian window

For oracle/notes/ratio-one-general.md §5, Step 2, (5.2). Conditional on
the ideal slope, take any measurable event of all k+1 grid values.
The first bound also works at zero slope. To change slope, first
compare to the centered reference and then scale its increments.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {l r T Λ x R m D : ℝ} {t : Fin (k+1) → Icc l r}
  {f : ℝ → ℝ} {L : ℝ≥0}
  {P : Measure (WindowPath l r)} [IsProbabilityMeasure P]

/-- The centered lattice starts at zero with independent increments of variance f(x)/Λ. -/
def latticeLaw (k : ℕ) (f : ℝ → ℝ) (x Λ : ℝ) : Measure (Fin (k+1) → ℝ) :=
  (normalProduct 0 (refVariance k f x Λ)).map gridPath

instance latticeLaw_probability (k : ℕ) (f : ℝ → ℝ) (x Λ : ℝ) :
    IsProbabilityMeasure (latticeLaw k f x Λ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_gridPath.aemeasurable).mpr inferInstance

/-- Equation (5.2) on the entire finite grid. -/
theorem WindowGaussian.grid_tv (hp : WindowGaussian f l r T P)
    (hf : H1Density f) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (hd : BoundedSlope 0 1 D f)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hx : x ∈ Ioo (0:ℝ) 1) (hR : 0 ≤ R) (ht : WindowGrid T Λ x R t)
    (s : ℝ) {E : Set (Fin (k+1) → ℝ)} (he : MeasurableSet E) :
    |P.real (driftPath f T x s t ⁻¹' E) - (latticeLaw k f x Λ).real E| ≤
      gaussError m D L R T Λ |s - deriv f x| := by
  have ht' := ht.increasing.monotone
  have hg := hp.grid_law hf ht.left ht.right ht' (gridDrift f T x s t)
  rw [← map_measureReal_apply (measurable_driftPath _ _ _ _ _) he,
    Measure.map_congr (hp.driftPath_ae hf ht.left ht.right ht' ht.start x s),
    ← Measure.map_map measurable_gridPath (measurable_gridIncrements _ _), hg.map_eq,
    latticeLaw, map_measureReal_apply measurable_gridPath he,
    map_measureReal_apply measurable_gridPath he]
  exact gauss_increment_tv hf hm hmin hd hl hx hR ht s (measurable_gridPath he)

/-- Cost in total variation of rescaling the centered lattice. -/
theorem latticeLaw_scale (hfx : 0 < f x) (hΛ : 0 < Λ)
    {s σ : ℝ} (hσ : σ ≠ 0) (hs : |s/σ-1| ≤ 1/2)
    {E : Set (Fin (k+1) → ℝ)} (he : MeasurableSet E) :
    |(latticeLaw k f x Λ).real ((fun z => |σ/s| • z) ⁻¹' E) -
      (latticeLaw k f x Λ).real E| ≤ 30 * √(k:ℝ) * |s/σ-1| := by
  have hw (i : Fin k) : 0 < refVariance k f x Λ i :=
    Real.toNNReal_pos.mpr (div_pos hfx hΛ)
  have hme : Measurable (fun z : Fin (k+1) → ℝ => |σ/s| • z) := by fun_prop
  rw [latticeLaw, map_measureReal_apply measurable_gridPath (hme he),
    map_measureReal_apply measurable_gridPath he]
  have h := normalProduct_scale hw hσ hs (measurable_gridPath he)
  simpa only [preimage_preimage, Function.comp_def, gridPath_smul] using h

/-- After rescaling the drifted path to use the true slope, the additional
error is proportional to the relative slope error times the square root
of the number of cells. -/
theorem WindowGaussian.scaled_grid_tv (hp : WindowGaussian f l r T P)
    (hf : H1Density f) (hm : 0 < m) (hmin : ∀ z ∈ Icc (0:ℝ) 1, m ≤ f z)
    (hd : BoundedSlope 0 1 D f)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hx : x ∈ Ioo (0:ℝ) 1) (hR : 0 ≤ R) (ht : WindowGrid T Λ x R t)
    {s : ℝ} (hσ : deriv f x ≠ 0) (hs : |s / deriv f x - 1| ≤ 1/2)
    {E : Set (Fin (k+1) → ℝ)} (he : MeasurableSet E) :
    |P.real ((fun g => |deriv f x / s| • driftPath f T x s t g) ⁻¹' E) -
      (latticeLaw k f x Λ).real E| ≤
      gaussError m D L R T Λ |s - deriv f x| + 30 * √(k:ℝ) * |s / deriv f x - 1| := by
  have hfx := hm.trans_le (hmin x (Ioo_subset_Icc_self hx))
  have hme : Measurable (fun z : Fin (k+1) → ℝ => |deriv f x / s| • z) := by fun_prop
  exact (abs_sub_le _ _ _).trans (add_le_add
    (hp.grid_tv hf hm hmin hd hl hx hR ht s (hme he))
    (latticeLaw_scale hfx ht.mesh hσ hs he))

end OracleCount.GridCone
