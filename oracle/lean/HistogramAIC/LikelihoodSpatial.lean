module
public import HistogramAIC.LikelihoodMotionTests
public import HistogramAIC.LikelihoodFixedBranch
import Mathlib.Tactic

/-! Spatial form of the two scheduled generators.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair

open Growth MeasureTheory

namespace MotionTest

variable {m n : ℕ}
variable [NeZero n] (A : Config n) (d : Fin 2) (i : Activation.Block n)

theorem simultaneous (P : Transport n → Transport.Selector m n → Sample m → Prop)
    (h : ∀ Y a, ∀ᵐ X ∂iid m, P (transport A d i Y) a X) :
    ∀ᵐ X ∂iid m, ∀ Y a, P (transport A d i Y) a X := by
  fin_cases d
  · refine Transport.ae_code (fun Y => binCount Y (start i) (stop i)) _ ?_ P h
    intro X Y e
    change transport A 0 i X = transport A 0 i Y
    unfold transport Broad.choose
    rw [ite_eq_left rfl,ite_eq_left rfl,e]
  · refine Transport.ae_code (fun Y k => (cell A).code (lower A.E i k) (upper A.E i k) Y) _ ?_ P h
    intro X Y e
    exact Rule.transport_code (layout i) (congrFun e)

theorem spatial {g : Sample m → ℝ} (hg : Differentiable ℝ g) (t : ℝ) :
    ∀ᵐ X ∂iid m, ∀ a : Transport.Selector m n, Transport.pick a X = localSample i X →
      let D := transport A d i (localSample i X)
      generator A d i g t X = fderiv ℝ (g ∘ D.branch a t) X (velocity A d i X) := by
  let P := fun (D : Transport n) (a : Transport.Selector m n) X =>
    fderiv ℝ (g ∘ D.branch a t) X (D.speed a X) =
      fderiv ℝ g (D.branch a t X) (D.speed a (D.branch a t X))
  have hs := simultaneous A d i P fun Y a =>
    (transport A d i Y).spatial a (fun Z => (stops A d i Y Z).2.2) hg t
  filter_upwards [hs] with X hx a ha
  have h := hx (localSample i X) a
  let D := transport A d i (localSample i X)
  have he : D.branch a t X = evolve A d i t X := by rw [Transport.branch,ha]; rfl
  have he' : Transport.pick a (evolve A d i t X) = localSample i (evolve A d i t X) := by
    rw [← he,D.pick_branch a (fun Z => (stops A d i _ Z).2.2),ha,he,decoded]
  have hr : transport A d i (localSample i (evolve A d i t X)) = D := by rw [decoded,restart]
  unfold P at h
  change fderiv ℝ (g ∘ D.branch a t) X (D.speed a X) = fderiv ℝ g (D.branch a t X) (D.speed a (D.branch a t X)) at h
  dsimp only [generator]
  unfold velocity
  rw [he] at h
  unfold Transport.speed at h
  rw [ha,he'] at h
  rw [hr]
  exact h.symm

end MotionTest
end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
