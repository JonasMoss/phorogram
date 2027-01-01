import Survey.Tame
import ClassRisk

/-! # The worst case over a class with poles

A class of densities with smoothness α in L^p. If 1/p > α, it has densities with poles. No estimator has a better
exponent on the class than the one below. This is the lower bound in Theorem 8 of oracle/entries/roughness.md. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey

/-- The densities f on [0,1] with ∫f² finite and (∫|f(x+h) - f(x)|^p dx)^(1/p) ≤ L h^α for 0 < h < 1. The integral runs
over the x for which x and x+h are in [0,1]. Values of f outside [0,1] do not matter. -/
structure StepClass (α p L : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  square : MemLp f 2 (volume.restrict (Icc 0 1))
  steps : ∀ h ∈ Ioo (0:ℝ) 1, ∫⁻ x in Icc 0 (1-h), ENNReal.ofReal (|f (x+h) - f x|^p) ≤ ENNReal.ofReal ((L * h^α)^p)

theorem stepClass_iff {α p L : ℝ} {f : ℝ → ℝ} : StepClass α p L f ↔ OracleCount.ClassRisk.InClass α p L f :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- **The worst case over a class.** Let 0 < α ≤ 1, p > 0, L > 0 and 0 ≤ b < 1/2 for b = 1/p - α. There is c > 0 such
that for all large n every estimator has a density in the class at which its mean loss is at least c n^(-r). Here r is
the smaller one of 2α/(2α+1) and (1-2b)/(1-b). An estimator is any measurable function of the sample and the place. -/
theorem class_bound {α p L b : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hp : 0 < p) (hL : 0 < L) (hb : b = 1/p - α)
    (h0 : 0 ≤ b) (h1 : b < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Sample n → ℝ → ℝ, Measurable (Function.uncurry h) →
      ∃ f, StepClass α p L f ∧ ENNReal.ofReal (c * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b)))) ≤
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h X x - f x)^2)) ∂samples f n := by
  subst hb
  simp only [stepClass_iff, samples_eq, unit_eq]
  exact OracleCount.ClassRisk.class_lower hα hα1 hp hL h0 h1

/-- **Poles are in these classes.** For 0 < β < 1/2 and 0 < α < 1 the density (1-β) x^(-β) is in the class with
1/p = α + β, for some L. So b = β. -/
theorem pole_in_class {α β : ℝ} (h0 : 0 < β) (h1 : β < 1/2) (hα : 0 < α) (hα1 : α < 1) :
    ∃ L : ℝ, 0 < L ∧ StepClass α (1/(α+β)) L (pole β) := by
  simp only [stepClass_iff]
  exact OracleCount.ClassRisk.pole_class h0 h1 hα hα1

end Survey
