module
public import GridCounts.PathStrong
import Mathlib.Tactic

/-! # Domination of the randomized sample path by the Gaussian law

For oracle/notes/ratio-one-general.md, §5, Moments. Conditioning the path
on the full record preserves the record domination, even for unbounded
nonnegative functionals of the path.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

namespace StrongWindow

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ} {l r C δ ε : ℝ}
  {J : Measure (LocalPoints × WindowPath l r)} [IsProbabilityMeasure J]
  (h : StrongWindow f n l r C δ ε J)

include h

theorem sample_path_dom (hn : 0 < n) :
    ENNReal.ofReal (1-(densLaw f).real (Ico l r)) •
      (J.condKernel ∘ₘ (iidLaw (densLaw f) n).map (fun X => localRecord (Ico l r) (draw n X)))
      ≤ J.snd := by
  have hj : J.condKernel ∘ₘ J.fst = J.snd := by
    rw [← Measure.snd_compProd,J.disintegrate]
  rw [← hj,h.record,← Measure.comp_smul]
  refine Measure.le_iff.mpr fun E he => ?_
  rw [Measure.bind_apply he J.condKernel.aemeasurable,Measure.bind_apply he J.condKernel.aemeasurable]
  exact lintegral_mono' (path_poisson_dom hn measurableSet_Ico) le_rfl

theorem sample_moment (hn : 0 < n) (hp : (densLaw f).real (Ico l r) ≤ 1/2)
    (F : WindowPath l r → ℝ≥0∞) :
    (∫⁻ g, F g ∂(J.condKernel ∘ₘ (iidLaw (densLaw f) n).map
      (fun X => localRecord (Ico l r) (draw n X)))) ≤ 2 * ∫⁻ g, F g ∂J.snd := by
  have h' := lintegral_mono' (h.sample_path_dom hn) (le_refl F)
  rw [lintegral_smul_measure,smul_eq_mul] at h'
  have h2 : (1:ℝ≥0∞) ≤ 2 * ENNReal.ofReal (1-(densLaw f).real (Ico l r)) := by
    have := ENNReal.ofReal_le_ofReal (show 1/2 ≤ 1-(densLaw f).real (Ico l r) by linarith)
    refine le_trans ?_ (mul_le_mul_right this 2)
    rw [← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine le_trans ?_ (mul_le_mul_right h' 2)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' h2

end StrongWindow
end OracleCount.GridCone
