module

public import Information.KL
public import Information.Joint
public import Information.Concentration
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Expected score after information-constrained selection
The reference law Q may be the product of the marginals of P. A single
quadratic exponential-moment estimate under Q suffices. -/

namespace OracleCount.Information
open MeasureTheory InformationTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The KL variational inequality in exponential-moment form. -/
theorem entropy_mgf {f : Ω → ℝ} {b : ℝ}
    (hkl : klDiv P Q ≠ ⊤) (hf : Integrable f P)
    (hi : Integrable (fun x => exp (f x)) Q)
    (hmgf : (∫ x, exp (f x) ∂Q) ≤ exp b) :
    (∫ x, f x ∂P) ≤ (klDiv P Q).toReal + b := by
  have hg : ∀ x, exp (f x - b) ≤ exp (f x) * exp (-b) := by
    intro x
    rw [sub_eq_add_neg, exp_add]
  have hh : (∫ x, exp (f x) * exp (-b) ∂Q) ≤ 1 := by
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hmgf (exp_pos _).le).trans (by
      rw [← exp_add, add_neg_cancel, exp_zero])
  have h := HistogramInfo.entropy_test hkl (hf.sub (integrable_const b))
    (hi.mul_const (exp (-b))) hg hh
  simp only [Pi.sub_apply] at h
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul] at h
  exact sub_le_iff_le_add.mp h

/-- Optimize the exponential tilt by taking the maximum of the quadratic
as a function of t. This also works for zero KL. -/
theorem expectation_transfer {S : Ω → ℝ} {a c m : ℝ}
    (hkl : klDiv P Q ≠ ⊤) (hS : Integrable S P) (hc : 0 < c) (hm : 0 < m)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun x => exp (-t * S x)) Q)
    (hmgf : ∀ t : ℝ, 0 < t →
      (∫ x, exp (-t * S x) ∂Q) ≤ exp (-t*a + c^2*t^2/(8*m))) :
    a - c * Real.sqrt ((klDiv P Q).toReal / (2*m)) ≤ ∫ x, S x ∂P := by
  let d := a - ∫ x, S x ∂P
  suffices d ≤ c * Real.sqrt ((klDiv P Q).toReal / (2*m)) by
    unfold d at this
    linarith
  rcases le_or_gt d 0 with hd|hd
  · exact hd.trans (by positivity)
  let t := 4*m*d/c^2
  have ht : 0 < t := by unfold t; positivity
  have hh := entropy_mgf hkl (hS.const_mul (-t)) (hi t ht) (hmgf t ht)
  rw [integral_const_mul] at hh
  have hmul : 2*m*d^2/c^2 ≤ (klDiv P Q).toReal := by
    calc
      _ = t*d - c^2*t^2/(8*m) := by unfold t; field_simp; ring
      _ ≤ _ := by unfold d; linarith
  have hs : d^2 ≤ (c * Real.sqrt ((klDiv P Q).toReal / (2*m)))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp at hmul ⊢
    nlinarith
  exact le_of_sq_le_sq hs (by positivity)

open ProbabilityTheory

/-- A score with bounded differences under iid sampling loses at most
c times the square root of half the information rate after selection. -/
theorem iid_selection_expectation {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ : Measure ((Fin n → ℝ) × Y)}
    [IsProbabilityMeasure ρ] {S : ((Fin n → ℝ) × Y) → ℝ} {a B c m : ℝ}
    (hx : ρ.fst = Measure.pi (fun _ : Fin n => μ))
    (hkl : mutualInfo ρ ≠ ⊤) (hS : Measurable S) (hb : ∀ z, |S z| ≤ B)
    (hc : 0 < c) (hm : 0 < m) (hcube : m^3 = n)
    (hd : ∀ y (i : Fin n) (x x' : Fin n → ℝ), (∀ j, j ≠ i → x j = x' j) →
      |S (x,y) - S (x',y)| ≤ c*m/n)
    (ha : ∀ y, a ≤ ∫ x, S (x,y) ∂Measure.pi (fun _ : Fin n => μ)) :
    a - c * Real.sqrt ((mutualInfo ρ).toReal / (2*m)) ≤ ∫ z, S z ∂ρ := by
  have mem (z) : S z ∈ Set.Icc (-B) B := abs_le.mp (hb z)
  have hsi : Integrable S ρ :=
    Integrable.of_mem_Icc (-B) B hS.aemeasurable (Filter.Eventually.of_forall mem)
  have hex (t : ℝ) : Integrable (fun z => exp (-t * S z)) (ρ.fst.prod ρ.snd) :=
    integrable_exp_mul_of_mem_Icc hS.aemeasurable (Filter.Eventually.of_forall mem)
  refine expectation_transfer (Q := ρ.fst.prod ρ.snd) hkl hsi hc hm (fun t _ => hex t) ?_
  intro t ht
  rw [integral_prod_symm _ (hex t)]
  refine (integral_mono (hex t).integral_prod_right (integrable_const
    (exp (-t*a + c^2*t^2/(8*m)))) ?_).trans_eq ?_
  · intro y
    simp only
    rw [hx]
    have hmeas : Measurable (fun x => S (x,y)) :=
      hS.comp (measurable_id.prodMk measurable_const)
    apply (product_mgf (P := μ) hmeas (fun x => hb (x,y)) (by positivity : 0 ≤ c*m/n)
      (hd y) (-t)).trans
    apply exp_le_exp.mpr
    refine add_le_add (mul_le_mul_of_nonpos_left (ha y) (by linarith)) (le_of_eq ?_)
    rw [← hcube]
    field_simp
  · rw [integral_const, probReal_univ, one_smul]

end OracleCount.Information
