module
public import GridCounts.GaussLaw
public import GridCounts.GaussCell
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Reconstruction of the drifted path from grid increments

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2). Both laws
use the same measurable map from increments to paths starting at zero.
It commutes with the constant scale factor in the lattice comparison.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {l r : ℝ}

def gridDrift (f : ℝ → ℝ) (T x s : ℝ) (t : Fin (k+1) → Icc l r) (i : Fin k) :=
  cellDrift f T x s (t i.castSucc).val (t i.succ).val

/-- At knot j, sum the first j increments. -/
def gridPath (z : Fin k → ℝ) (j : Fin (k+1)) := Fin.partialSum z j

def driftPath (f : ℝ → ℝ) (T x s : ℝ) (t : Fin (k+1) → Icc l r)
    (g : WindowPath l r) (j : Fin (k+1)) :=
  g (t j) + cellDrift f T x s l (t j).val

@[fun_prop]
theorem measurable_gridPath : Measurable (gridPath (k := k)) := by
  apply measurable_pi_iff.mpr
  intro j
  induction j using Fin.induction with
  | zero => simp only [gridPath,Fin.partialSum_zero]; exact measurable_const
  | succ i ih =>
    simp only [gridPath,Fin.partialSum_succ]
    exact ih.add (measurable_pi_apply i)

@[fun_prop]
theorem measurable_driftPath (f : ℝ → ℝ) (T x s : ℝ) (t : Fin (k+1) → Icc l r) :
    Measurable (driftPath f T x s t) :=
  Continuous.measurable (by unfold driftPath; fun_prop)

theorem gridPath_smul (c : ℝ) (z : Fin k → ℝ) :
    gridPath (c • z) = c • gridPath z := by
  funext j
  simp only [Pi.smul_apply,gridPath]
  induction j using Fin.induction with
  | zero => simp
  | succ i ih => rw [Fin.partialSum_succ,Fin.partialSum_succ,ih,Pi.smul_apply,smul_add]

private theorem cellDrift_add {f : ℝ → ℝ} {a b c : ℝ} (hf : H1Density f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) (T x s : ℝ) :
    cellDrift f T x s a b + cellDrift f T x s b c = cellDrift f T x s a c := by
  have h : ContinuousOn f (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hf.ac.continuousOn
  have h' : Continuous (stepLine f x s) := by unfold stepLine; fun_prop
  have hi : ContinuousOn (fun t => f t-stepLine f x s t) (Icc 0 1) := h.sub h'.continuousOn
  unfold cellDrift
  rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals
    ((hi.mono (Icc_subset_Icc ha (hbc.trans hc))).intervalIntegrable_of_Icc hab)
    ((hi.mono (Icc_subset_Icc (ha.trans hab) hc)).intervalIntegrable_of_Icc hbc)]

theorem WindowGaussian.driftPath_ae {f : ℝ → ℝ} {T : ℝ} {G : Measure (WindowPath l r)}
    (h : WindowGaussian f l r T G) (hf : H1Density f) (hl : 0 ≤ l) (hr : r ≤ 1)
    {t : Fin (k+1) → Icc l r} (ht : Monotone t) (h₀ : (t 0).val = l) (x s : ℝ) :
    driftPath f T x s t =ᵐ[G] gridPath ∘ gridIncrements t (gridDrift f T x s t) := by
  have hlr := (t 0).property.1.trans (t 0).property.2
  filter_upwards [h.starts_zero hlr] with g hg
  have hg₀ : g (t 0) = 0 := by rwa [show t 0 = ⟨l,left_mem_Icc.mpr hlr⟩ from Subtype.ext h₀]
  funext j
  simp only [driftPath,Function.comp_apply,gridPath]
  induction j using Fin.induction with
  | zero => simp [hg₀,h₀,cellDrift]
  | succ i ih =>
    rw [Fin.partialSum_succ,← ih,gridIncrements,gridDrift,← cellDrift_add hf hl
      (t i.castSucc).property.1 (ht (Fin.castSucc_le_succ i)) ((t i.succ).property.2.trans hr)]
    ring

end OracleCount.GridCone
