module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Combining the visit and oscillation envelopes

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The fourth
moment bound for visits and the 32nd moment bound for oscillations
apply to the same sample. Young's inequality gives a second moment
without an independence assumption.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_product_sq (u w : ℝ) :
    (1 + u * (1 + w^2))^2 ≤ 20*(1 + u^4 + w^32) := by
  linarith only [sq_nonneg (1-u),sq_nonneg (1-u*w^2),sq_nonneg (u-u*w^2),
    sq_nonneg (1-u^2),sq_nonneg (u^2-w^4),sq_nonneg (1-w^8),
    sq_nonneg (1-w^16),sq_nonneg (u^2),sq_nonneg (w^16)]

theorem visit_osc_product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U W : Ω → ℝ} {A B : ℝ}
    (hu : Measurable U) (hw : Measurable W)
    (hi : Integrable (fun X => U X ^ 4) P) (hj : Integrable (fun X => W X ^ 32) P)
    (ha : (∫ X, U X ^ 4 ∂P) ≤ A) (hb : (∫ X, W X ^ 32 ∂P) ≤ B) :
    let V := fun X => 1 + U X * (1 + W X ^ 2)
    Integrable (fun X => V X ^ 2) P ∧ (∫ X, V X ^ 2 ∂P) ≤ 20*(1+A+B) := by
  intro V
  have hV : Measurable V := measurable_const.add (hu.mul (measurable_const.add (hw.pow_const 2)))
  have h₁ : Integrable (fun X => 1 + U X ^ 4) P := (integrable_const _).add hi
  have h₂ : Integrable (fun X => 20*(1 + U X ^ 4 + W X ^ 32)) P :=
    (h₁.add hj).const_mul _
  have h₃ : Integrable (fun X => V X ^ 2) P :=
    h₂.mono' (hV.pow_const _).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact visit_product_sq _ _)
  refine ⟨h₃,(integral_mono h₃ h₂ (fun X => visit_product_sq _ _)).trans ?_⟩
  rw [integral_const_mul,integral_add h₁ hj,integral_add (integrable_const _) hi,
    integral_const,probReal_univ,one_smul]
  gcongr

end OracleCount.GridCone
