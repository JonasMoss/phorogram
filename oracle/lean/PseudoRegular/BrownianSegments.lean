module

public import PseudoRegular.BrownianWindow
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # Independent Brownian windows

Time windows may touch at endpoints. Joint Gaussianity and vanishing
covariances give independence of all countable dense evaluations, which
determine each continuous segment by a measurable inverse.
-/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


variable {ι : Type*} {a d : ι → ℝ}

private theorem window_cov_zero (h : IsPreBrownianReal W P) {s t u v : ℝ≥0}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    cov[fun ω => W t ω - W s ω, fun ω => W v ω - W u ω; P] = 0 := by
  have := h.isGaussianProcess.isProbabilityMeasure
  rw [covariance_fun_sub_fun_sub]
  · simp only [h.covariance_fun_eval, min_eq_left htu, min_eq_left (htu.trans huv),
      min_eq_left (hst.trans htu), min_eq_left (hst.trans (htu.trans huv))]
    ring
  all_goals exact (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- Independent time restrictions, with arbitrary deterministic times inside each interval. -/
theorem independent_window_eval (h : IsPreBrownianReal W P)
    (hd : ∀ i, 0 ≤ d i) (hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i)
    {T : Type*} (u : ι → T → unitInterval) :
    iIndepFun (fun i ω t => W (a i + d i*(u i t).val).toNNReal ω - W (a i).toNNReal ω) P := by
  let l := fun i => (a i).toNNReal
  let r := fun i t => (a i + d i*(u i t).val).toNNReal
  have hl i t : l i ≤ r i t :=
    Real.toNNReal_mono (le_add_of_nonneg_right (mul_nonneg (hd i) (u i t).property.1))
  have hr i j t (hij : a i + d i ≤ a j) : r i t ≤ l j :=
    Real.toNNReal_mono ((add_le_add_right
      (mul_le_of_le_one_right (hd i) (u i t).property.2) (a i)).trans hij)
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (X := fun i t ω => W (r i t) ω - W (l i) ω) ?_ ?_ ?_
  · apply h.isGaussianProcess.of_isGaussianProcess
    rintro ⟨i,t⟩
    refine ⟨{l i, r i t},
      { toFun := fun x => x ⟨r i t, by simp⟩ - x ⟨l i, by simp⟩
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp; ring }, ?_⟩
    intro ω
    rfl
  · exact fun i t => (h.aemeasurable _).sub (h.aemeasurable _)
  · intro i j hij s t
    rcases hs i j hij with he | he
    · exact window_cov_zero h (hl i s) (hr i j s he) (hl j t)
    rw [covariance_comm]
    exact window_cov_zero h (hl j t) (hr j i t he) (hl i s)

/-- Brownian windows on nonoverlapping intervals are jointly independent. -/
theorem brownianWindow_indep (h : IsBrownianReal W P)
    (hd : ∀ i, 0 ≤ d i) (hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i) :
    iIndepFun (fun i => brownianWindow W (a i) (d i)) P := by
  have hI := independent_window_eval h.toIsPreBrownianReal hd hs
    (fun _ => denseSeq unitInterval)
  have hm := hI.comp (fun _ => dense_window_embedding.invFun)
    (fun _ => dense_window_embedding.measurable_invFun)
  refine iIndepFun.congr (fun i => ?_) hm
  filter_upwards [brownianWindow_ae h (a i) (d i)] with ω hw
  simp only [Function.comp_apply, ← hw]
  exact dense_window_embedding.leftInverse_invFun _

theorem windowMk_indep (h : IsBrownianReal W P)
    (hd : ∀ i, 0 ≤ d i) (hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i) :
    iIndepFun (fun i => windowMk h (a i) (d i)) P :=
  iIndepFun.congr (fun i => (brownianWindow_meas h (a i) (d i)).ae_eq_mk)
    (brownianWindow_indep h hd hs)

end OracleCount.PseudoRegular
