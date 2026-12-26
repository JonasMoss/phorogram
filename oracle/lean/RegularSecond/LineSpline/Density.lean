module

public import RegularSecond.LineSpline.Variation
public import RegularSecond.Spline.Pair
public import RegularSecond.Spline.Av

/-! # The density and the law of one observation -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (bdd_int)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v u : ℝ → ℝ} {C : ℝ}

/-- A density on U with slope v, whose modulus is $(Ct)^{1/2}$. -/
structure Dens (U : Set ℝ) (f v : ℝ → ℝ) (C : ℝ) : Prop where
  dom : IsDom U
  h1 : H1 U f v
  mod : Mod U v C 1
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : ∫ x, f x = 1

/-- The law of one observation. -/
def law (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

/-- A bound for f. -/
def top (v : ℝ → ℝ) : ℝ := √(∫ x, v x ^ 2) + 1

theorem top_pos (v : ℝ → ℝ) : 0 < top v := by unfold top; positivity

namespace Dens
variable (D : Dens U f v C)
include D

theorem le_top (x : ℝ) : f x ≤ top v := by
  have h1 := D.h1.osc_sup D.dom one_pos x
  rw [one_mul] at h1
  have h2 := (le_abs_self _).trans (abs_le_sqrt h1)
  have h3 : avg f 1 0 x ≤ 1 := by
    rw [avg, div_one, ← D.mass]
    exact setIntegral_le_integral D.integrable (.of_forall D.nonneg)
  rw [dev] at h2
  rw [top]; linarith

theorem weak : WeakDensity f :=
  ⟨D.nonneg, D.integrable, D.mass, D.h1.sq, D.h1.meas D.dom, fun _ _ =>
    ⟨top v, by rintro _ ⟨x, _, rfl⟩; exact D.le_top x⟩⟩

theorem prob : IsProbabilityMeasure (law f) := D.weak.isProbability

theorem int_law (u : ℝ → ℝ) : ∫ x, u x ∂law f = ∫ x, f x * u x := D.weak.integral_law u

theorem int_le (h0 : ∀ x, 0 ≤ u x) (hu : Integrable u) : ∫ x, u x ∂law f ≤ top v * ∫ x, u x := by
  rw [D.int_law, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (D.nonneg x) (h0 x))
    (hu.const_mul _) (.of_forall fun x => mul_le_mul_of_nonneg_right (D.le_top x) (h0 x))

/-- Observations lie in U. -/
theorem ae_mem (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, ∀ i : Fin n, X i ∈ U := by
  have := D.prob
  have h1 : ∀ᵐ x ∂law f, x ∈ U := by
    rw [law, ae_withDensity_iff (D.h1.meas D.dom).ennreal_ofReal]
    refine .of_forall fun x hx => ?_
    by_contra h
    exact hx (by simp [D.h1.off x h])
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => law f) i).quasiMeasurePreserving.ae h1

end Dens

end OracleCount.RegularSecond.LineSpline
