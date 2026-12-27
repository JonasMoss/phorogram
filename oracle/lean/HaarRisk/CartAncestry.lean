module
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! See oracle/notes/cart-ancestry.md. Deterministic contact comparison and
the product test for independent scores. The range estimate, the window
construction and the simulation are outside these statements. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Ancestry

/-- Work in fractions of the parent length and divide heights by its square.
Here d is the displacement of the winner from the middle, t the displacement
of a challenger from the winner, v and w their contrast denominators.
The winner inequality is multiplied through by the denominators. -/
theorem contact {A M v w d t z Δ : ℝ}
    (hA : A ≤ 0.867) (hM : A - 0.0401 ≤ M) (hpos : 0 ≤ M)
    (hv : 0 < v) (hv1 : v ≤ 1)
    (hx : v^2 = 1 - 4*d^2) (hy : w^2 = 1 - 4*(d+t)^2)
    (hwin : z ≤ t*Δ - A*(w^2-v^2) + M*(w-v)) :
    z ≤ (Δ + 8*A*d - 4*M*d/v)*t + 1.82*t^2 := by
  have hs : w-v ≤ -(4*d*t)/v - 2*t^2 := by
    apply (mul_le_mul_iff_of_pos_right hv).mp
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hv.ne']
    nlinarith [sq_nonneg (w-v), mul_nonneg (sub_nonneg.mpr hv1) (sq_nonneg t)]
  have hc : 4*A - 2*M ≤ 1.82 := by linarith
  have he : w^2-v^2 = -8*d*t - 4*t^2 := by nlinarith
  rw [he] at hwin
  have hh : 4*M*d/v*t = -(M*(-(4*d*t)/v)) := by ring
  rw [sub_mul, hh]
  linarith [mul_le_mul_of_nonneg_left hs hpos, mul_le_mul_of_nonneg_right hc (sq_nonneg t)]

open ProbabilityTheory MeasureTheory

/-- A test at any prespecified positive null threshold. No Gaussian or
asymptotic approximation for the distribution of the sample average. -/
theorem product_test {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {q : ℝ} (hq : 0 < q) (hind : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 8)
    (hnull : ∀ i, ∫ ω, X i ω ∂μ ≤ q) :
    μ.real {ω | 1000 * q ^ Fintype.card ι ≤ ∏ i, X i ω} ≤ 1/1000 := by
  let F := fun ω => ∏ i, X i ω
  have hF (ω) : 0 ≤ F ω := Finset.prod_nonneg fun i _ => (hb i ω).1
  have hI : Integrable F μ := by
    have hmeas : Measurable F := Finset.measurable_fun_prod _ (fun i _ => hm i)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∏ _i : ι, (8:ℝ))
      (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF ω)]
    exact Finset.prod_le_prod₀ (fun i _ => (hb i ω).1) (fun i _ => (hb i ω).2)
  have hp : ∫ ω, F ω ∂μ ≤ q ^ Fintype.card ι := by
    unfold F
    rw [hind.integral_fun_prod_eq_prod_integral (fun i => (hm i).aestronglyMeasurable)]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun i => ∫ ω, X i ω ∂μ) (g := fun _ => q)
      (fun i _ => integral_nonneg fun ω => (hb i ω).1) (fun i _ => hnull i)
  have h := (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hF) hI
    (1000 * q ^ Fintype.card ι)).trans hp
  apply (mul_le_mul_iff_right₀ (show 0 < 1000 * q ^ Fintype.card ι by positivity)).mp
  exact h.trans (by linarith)

end OracleCount.Cart.Ancestry
