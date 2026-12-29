module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Affinity controls the error on every event

For oracle/notes/ratio-one-general.md §5, (5.2). We can sum squared errors
over a finite grid before taking a square root.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem tv_point (a b t : ℝ) :
    8 * t * |a ^ 2 - b ^ 2| ≤
      16 * (a ^ 2 + b ^ 2 - 2 * (a * b)) + 2 * t ^ 2 * (a ^ 2 + b ^ 2) := by
  rcases le_total 0 (a ^ 2 - b ^ 2) with h|h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (4 * (a - b) - t * (a + b)), sq_nonneg (t * (a - b))]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (4 * (a - b) + t * (a + b)), sq_nonneg (t * (a - b))]

/-- The integrated square-root difference controls the error on any event.
Use the pointwise quadratic inequality at the L¹ distance of the densities. -/
theorem density_tv {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (mf : Measurable f) (mg : Measurable g) (fi : Integrable f μ) (gi : Integrable g μ)
    (fn : ∫ x, f x ∂μ = 1) (gn : ∫ x, g x ∂μ = 1) (E : Set α) :
    |(∫ x in E, f x ∂μ) - ∫ x in E, g x ∂μ| ≤
      √(8 * (1 - ∫ x, √(f x) * √(g x) ∂μ)) := by
  let h := fun x => √(f x) * √(g x)
  have hi : Integrable h μ := by
    refine (fi.add gi).mono' (mf.sqrt.mul mg.sqrt).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    dsimp [h]
    rw [abs_of_nonneg (by positivity)]
    linarith [sq_nonneg (√(f x) - √(g x)), Real.sq_sqrt (hf x), Real.sq_sqrt (hg x),
      hf x, hg x]
  let t := ∫ x, |f x - g x| ∂μ
  have ti : Integrable (fun x => |f x - g x|) μ := (fi.sub gi).abs
  have st : |(∫ x in E, f x ∂μ) - ∫ x in E, g x ∂μ| ≤ t := by
    rw [← integral_sub fi.integrableOn gi.integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact setIntegral_le_integral ti (ae_of_all _ fun _ => abs_nonneg _)
  have si : Integrable (fun x => f x + g x) μ := fi.add gi
  have ai : Integrable (fun x => f x + g x - 2 * h x) μ := si.sub (hi.const_mul _)
  have hm := integral_mono (ti.const_mul (8*t))
    ((ai.const_mul 16).add (si.const_mul (2 * t ^ 2))) (fun x => by
      have hp := tv_point √(f x) √(g x) t
      rw [Real.sq_sqrt (hf x), Real.sq_sqrt (hg x)] at hp
      exact hp)
  simp only [Pi.add_apply, integral_add (ai.const_mul _) (si.const_mul _),
    integral_const_mul, integral_sub si (hi.const_mul _), integral_add fi gi, fn, gn] at hm
  have ht : 0 ≤ t := (abs_nonneg _).trans st
  refine st.trans ?_
  rw [← Real.sqrt_sq ht]
  apply Real.sqrt_le_sqrt
  change t^2 ≤ 8 * (1 - ∫ x, h x ∂μ)
  change 8 * t * t ≤ 16 * (1 + 1 - 2 * ∫ x, h x ∂μ) + 2 * t ^ 2 * (1 + 1) at hm
  linarith only [hm]

/-- Truncating each affinity at one can only enlarge the discrepancy. -/
theorem affinity_prod_bound {ι : Type*} (s : Finset ι) (a e : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (he : ∀ i, 0 ≤ e i) (hb : ∀ i, 1 - a i ≤ e i) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rcases le_total (a i) 1 with h|h
    · have hs : 0 ≤ ∑ j ∈ s, e j := Finset.sum_nonneg fun j _ => he j
      linarith only [hb i, mul_le_mul_of_nonneg_left ih (ha i),
        mul_le_mul_of_nonneg_right h hs]
    · have hp : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg fun j _ => ha j
      linarith only [he i, ih, mul_le_mul_of_nonneg_right h hp]

end OracleCount.GridCone
