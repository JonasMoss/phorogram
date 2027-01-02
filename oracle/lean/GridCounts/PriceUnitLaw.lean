module
public import GridCounts.ConeGaussianModel
public import GridCounts.GaussPath
import Mathlib.Tactic

/-! # Reading two-sided Brownian motion on a finite grid

For oracle/notes/ratio-one-general.md §3, (3.2). The increments of
the path on a translated grid have the same law as the independent
Gaussian increments used for the finite-window count.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


def lineSteps (k : ℕ) (a u : ℝ) (p : Path × Path) (i : Fin k) :=
  linePath p (a+u*i.succ.val) - linePath p (a+u*i.val)

def lineGrid (k : ℕ) (a u : ℝ) (p : Path × Path) (i : Fin (k+1)) :=
  linePath p (a+u*i.val) - linePath p a

theorem lineSteps_law (k : ℕ) (a : ℝ) {u : ℝ} (hu : 0 < u) :
    MeasurePreserving (lineSteps k a u) lineLaw
      (normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)) := by
  have hi := (latticeNoise_indep a hu).precomp (g := fun i : Fin k => (i.val:ℤ))
    (fun _ _ he => Fin.ext (Int.ofNat_inj.mp he))
  have h (i : Fin k) : (fun p => lineSteps k a u p i) =
      (fun x => √u*x) ∘ latticeNoise a u i.val := by
    funext p
    simp only [lineSteps,Fin.val_succ,Function.comp_apply,latticeNoise,latticeWalk,Pi.sub_apply,
      Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_add,Nat.cast_one,← mul_sub,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hu).ne']
  have hind : iIndepFun (fun i p => lineSteps k a u p i) lineLaw := by
    refine iIndepFun.congr ?_ (hi.comp (fun _ x => √u*x) (fun _ => measurable_const_mul _))
    intro i
    exact Filter.EventuallyEq.of_eq (h i).symm
  have hl : HasLaw (lineSteps k a u) (normalProduct 0 (fun _ => u.toNNReal)) lineLaw := by
    refine hind.hasLaw_pi (μ := fun _ => gaussianReal 0 u.toNNReal) ?_
    intro i
    rw [h]
    have hs := gaussianReal_const_mul (latticeNoise_law a hu i.val) (√u)
    have he : NNReal.mk ((√u)^2) (sq_nonneg _) * 1 = u.toNNReal := by
      apply NNReal.eq
      simp [Real.coe_toNNReal _ hu.le,Real.sq_sqrt hu.le]
    rw [he,mul_zero] at hs
    exact hs
  exact ⟨by unfold lineSteps linePath; fun_prop,hl.map_eq⟩

theorem lineGrid_eq (k : ℕ) (a u : ℝ) :
    lineGrid k a u = gridPath ∘ lineSteps k a u := by
  funext p i
  induction i using Fin.induction with
  | zero => simp [gridPath,lineGrid]
  | succ i ih =>
    simp only [Function.comp_apply,lineGrid,gridPath,Fin.val_castSucc] at ih ⊢
    rw [Fin.partialSum_succ,← ih,lineSteps]
    ring

theorem lineGrid_law (k : ℕ) (a : ℝ) {u : ℝ} (hu : 0 < u) :
    MeasurePreserving (lineGrid k a u) lineLaw
      ((normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)).map gridPath) := by
  rw [lineGrid_eq]
  have hp := lineSteps_law k a hu
  exact ⟨measurable_gridPath.comp hp.measurable,by
    rw [← Measure.map_map measurable_gridPath hp.measurable,hp.map_eq]⟩

end OracleCount.GridCone
