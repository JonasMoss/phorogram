module
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! Gaussian increments on a deterministic clock. The future increment
is independent of the whole vector of past increments at any finite set
of times. We only need single-time measurability, not continuous paths. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

structure GaussianClock {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ → Ω → ℝ) (A : ℝ → ℝ) : Prop where
  gaussian : IsGaussianProcess X μ
  measurable : ∀ t, Measurable (X t)
  centered : ∀ t, (∫ ω, X t ω ∂μ) = 0
  cov : ∀ s t, cov[X s, X t; μ] = A (min s t)

namespace GaussianClock

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
  {A : ℝ → ℝ} {l r t : ℝ} (h : GaussianClock μ X A)
include h

theorem integrable_sq (l t : ℝ) : Integrable (fun ω => (X t ω-X l ω)^2) μ :=
  (h.gaussian.hasGaussianLaw_sub (s := t) (t := l)).memLp_two.integrable_sq

theorem increment_mean (l t : ℝ) : (∫ ω, (X t - X l) ω ∂μ) = 0 := by
  simp only [Pi.sub_apply]
  rw [integral_sub (h.gaussian.hasGaussianLaw_eval t).integrable
    (h.gaussian.hasGaussianLaw_eval l).integrable, h.centered, h.centered, sub_zero]

theorem increment_cov (a b c d : ℝ) :
    cov[X b-X a,X d-X c; μ] =
    A (min b d) - A (min b c) - A (min a d) + A (min a c) := by
  have := h.gaussian.isProbabilityMeasure
  have hm (u : ℝ) := (h.gaussian.hasGaussianLaw_eval u).memLp_two
  rw [covariance_sub_sub (hm b) (hm a) (hm d) (hm c)]
  simp only [h.cov]

theorem second (hlr : l ≤ r) :
    (∫ ω, (X r ω-X l ω)^2 ∂μ) = A r - A l := by
  have he := h.increment_cov l r l r
  simp only [covariance,h.increment_mean,sub_zero,min_self,min_eq_left hlr,
    min_eq_right hlr,sub_add_cancel] at he
  simpa only [sq,Pi.sub_apply] using he

theorem indep (ht : t ∈ Icc l r) (S : Finset ℝ) (hs : ∀ u ∈ S, u ∈ Icc l t) :
    IndepFun (fun ω => fun u : S => X u.val ω - X l ω) (X r - X t) μ := by
  let U := fun u : S => X u.val - X l
  let V := fun _ : Unit => X r - X t
  have hj : IsGaussianProcess (Sum.elim U V) μ := by
    apply h.gaussian.of_isGaussianProcess
    intro i
    obtain ⟨a,b,he⟩ : ∃ a b, Sum.elim U V i = X b - X a := by
      cases i with
      | inl u => exact ⟨l,u.val,rfl⟩
      | inr _ => exact ⟨t,r,rfl⟩
    rw [he]
    exact ⟨{a,b},
      { toFun x := x ⟨b,by simp⟩ - x ⟨a,by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp⟩
  have hi := hj.indepFun_of_covariance_eq_zero
    (fun u => ((h.measurable u.val).sub (h.measurable l)).aemeasurable)
    (fun _ => ((h.measurable r).sub (h.measurable t)).aemeasurable)
    (fun u _ => by
      have hu := (hs u.val u.property).2
      unfold U V
      rw [h.increment_cov,min_eq_left (hu.trans ht.2),min_eq_left hu,
        min_eq_left (ht.1.trans ht.2),min_eq_left ht.1]
      ring)
  exact hi.comp measurable_id (measurable_pi_apply ())

theorem ort (ht : t ∈ Icc l r) (S : Finset ℝ) (hs : ∀ u ∈ S, u ∈ Icc l t)
    (φ : (S → ℝ) → ℝ) (hφ : Measurable φ)
    (_hi : Integrable (fun ω => φ (fun u => X u.val ω - X l ω)^2) μ) :
    (∫ ω, φ (fun u => X u.val ω - X l ω) * (X r ω-X t ω) ∂μ) = 0 := by
  have hm : Measurable (fun ω => fun u : S => X u.val ω - X l ω) :=
    Measurable.of_eval fun u => (h.measurable u.val).sub (h.measurable l)
  have he := ((h.indep ht S hs).comp hφ measurable_id).integral_mul_eq_mul_integral
    (hφ.comp hm).aestronglyMeasurable ((h.measurable r).sub (h.measurable t)).aestronglyMeasurable
  exact he.trans (by rw [Function.id_comp,h.increment_mean,mul_zero])

end GaussianClock
end OracleCount.HaarRisk
