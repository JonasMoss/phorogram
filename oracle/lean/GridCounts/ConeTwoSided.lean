module
public import GridCounts.ConeLineRate
public import GridCounts.ConeWiener
public import TautString.Motion
import Mathlib.Tactic

/-! # Concrete Gaussian model on the line

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Two independent Wiener
paths give the two halves of the process. At each deterministic origin its
rightward increments form a Brownian motion, even across the join.
-/

open Set MeasureTheory ProbabilityTheory Real OracleCount.TautString
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}

theorem twoSided_right (h₁ : IsBrownianReal W₁ P) (h₂ : IsBrownianReal W₂ P)
    (hi : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P) (D : ℝ) :
    IsBrownianReal (fun (t : ℝ≥0) ω => twoSided W₁ W₂ (D+t) ω - twoSided W₁ W₂ D ω) P := by
  have h := h₁.toIsPreBrownianReal
  have g := h₂.toIsPreBrownianReal
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw ?_ ?_,?_⟩
  · intro t
    have hl := twoSided_step h g hi (show D ≤ D+(t:ℝ) by simp)
    simpa only [add_sub_cancel_left, Real.toNNReal_coe] using hl
  · intro n t ht
    let v := fun i => D + (t i : ℝ)
    have hv : Monotone v := fun _ _ hij => add_le_add_right (NNReal.coe_le_coe.mpr (ht hij)) D
    simp only [sub_sub_sub_cancel_right]
    apply ((twoSided_gaussian h g hi).hasGaussianLaw_increments
      (t := v)).iIndepFun_of_covariance_eq_zero
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij|hij
    · exact twoSided_inc h g hi (hv (Fin.castSucc_le_succ i))
        (hv (Fin.succ_le_castSucc_iff.mpr hij)) (hv (Fin.castSucc_le_succ j))
    · rw [covariance_comm]
      exact twoSided_inc h g hi (hv (Fin.castSucc_le_succ j))
        (hv (Fin.succ_le_castSucc_iff.mpr hij)) (hv (Fin.castSucc_le_succ i))
  · filter_upwards [h₁.cont,h₂.cont] with ω a b
    unfold twoSided
    fun_prop

open OracleCount.Penalised.Local

/-- The right and left halves live on distinct coordinates. -/
def linePath (p : Path × Path) (x : ℝ) : ℝ :=
  p.1 x.toNNReal + p.2 (-x).toNNReal

private theorem projection_brownian {f : Path × Path → Path}
    (hf : MeasurePreserving f (wiener.prod wiener) wiener) :
    IsBrownianReal (fun (t : ℝ≥0) p => f p t) (wiener.prod wiener) := by
  refine ⟨⟨fun I => (wiener_brownian.toIsPreBrownianReal.hasLaw I).comp hf.hasLaw⟩,?_⟩
  exact .of_forall fun p => (f p).continuous.comp NNReal.continuous_coe

theorem linePath_brownian (D : ℝ) :
    IsBrownianReal (fun (t : ℝ≥0) p => linePath p (D+t) - linePath p D) (wiener.prod wiener) := by
  apply twoSided_right (projection_brownian measurePreserving_fst)
    (projection_brownian measurePreserving_snd) _ D
  exact indepFun_prod (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
    (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)

/-- One site works for all eligible finite intervals on the entire lattice,
and by forcesSite.mem_line for every bi-infinite optimum as well. -/
theorem wiener_line_rate :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < u₀ ∧
      ∀ a u L d : ℝ, 0 < u → u ≤ u₀ → 1 ≤ d →
      (wiener.prod wiener).real {p | ¬ lineSite (linePath p) a u L d} ≤
        C * exp (-c*√d) :=
  gaussian_line_rate (Y := linePath) linePath_brownian

end OracleCount.GridCone
