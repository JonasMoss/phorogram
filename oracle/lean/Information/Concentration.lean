module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! McDiarmid for bounded scores by integrating one coordinate at a time. -/
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace OracleCount.Information

private theorem one_mgf {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ}
    {d : ℝ} (hg : Measurable g) (hd : 0 ≤ d) (ho : ∀ x y, |g x - g y| ≤ d) (t : ℝ) :
    (∫ x, exp (t * g x) ∂P) ≤ exp (t * (∫ x, g x ∂P) + d^2*t^2/8) := by
  let a := sInf (Set.range g)
  have low : BddBelow (Set.range g) := by
    refine ⟨g 0 - d, ?_⟩
    rintro _ ⟨z, rfl⟩
    linarith [(abs_le.mp (ho 0 z)).2]
  have range : ∀ᵐ x ∂P, g x ∈ Set.Icc a (a+d) := by
    filter_upwards with x
    refine ⟨csInf_le low ⟨x, rfl⟩, sub_le_iff_le_add.mp ?_⟩
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    linarith [(abs_le.mp (ho x z)).2]
  have h := (hasSubgaussianMGF_of_mem_Icc hg.aemeasurable range).mgf_le t
  simp only [mgf, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_two, coe_nnNorm,
    Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hd] at h
  rw [exp_add]
  convert mul_le_mul_of_nonneg_left h (exp_pos (t * ∫ x, g x ∂P)).le using 1
  · rw [← integral_const_mul]
    congr 1
    ext x
    rw [← exp_add]
    ring_nf
  · ring_nf

public theorem product_mgf {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : (Fin n → ℝ) → ℝ} {B d : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hd : 0 ≤ d)
    (hl : ∀ (i : Fin n) (x y : Fin n → ℝ), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ d)
    (t : ℝ) :
    (∫ x, exp (t * f x) ∂Measure.pi (fun _ : Fin n => P)) ≤
      exp (t * (∫ x, f x ∂Measure.pi (fun _ : Fin n => P)) + n*d^2*t^2/8) := by
  induction n with
  | zero =>
    have he : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [he]
    simp
  | succ n ih =>
    let i : Fin (n+1) := 0
    let Q := Measure.pi (fun _ : Fin n => P)
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
    let F := fun z => f (E z)
    let g := fun x => ∫ y, F (x,y) ∂Q
    have hF : Measurable F := hf.comp E.measurable
    have hFx (x : ℝ) : Measurable (fun y => F (x,y)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have mem (z) : F z ∈ Set.Icc (-B) B := abs_le.mp (hb _)
    have hi : Integrable F (P.prod Q) :=
      Integrable.of_mem_Icc (-B) B hF.aemeasurable (Filter.Eventually.of_forall mem)
    have hix (x : ℝ) : Integrable (fun y => F (x,y)) Q :=
      Integrable.of_mem_Icc (-B) B (hFx x).aemeasurable (Filter.Eventually.of_forall fun _ => mem _)
    have he : Integrable (fun z => exp (t * F z)) (P.prod Q) :=
      integrable_exp_mul_of_mem_Icc hF.aemeasurable (Filter.Eventually.of_forall mem)
    have hg : Measurable g := hF.stronglyMeasurable.integral_prod_right'.measurable
    have go (x y : ℝ) : |g x - g y| ≤ d := by
      unfold g
      rw [← integral_sub (hix x) (hix y), ← norm_eq_abs]
      have hh : ∀ᵐ z ∂Q, ‖F (x,z) - F (y,z)‖ ≤ d := by
        filter_upwards with z
        rw [norm_eq_abs]
        apply hl i
        intro k hk
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        change i.insertNth (α := fun _ => ℝ) x z (i.succAbove j) =
               i.insertNth (α := fun _ => ℝ) y z (i.succAbove j)
        simp
      simpa using norm_integral_le_of_norm_le_const hh
    have gb (x : ℝ) : g x ∈ Set.Icc (-B) B := by
      apply abs_le.mp
      rw [← norm_eq_abs]
      have hh : ∀ᵐ y ∂Q, ‖F (x,y)‖ ≤ B := by
        filter_upwards with y
        exact (norm_eq_abs _).trans_le (hb _)
      simpa [g] using norm_integral_le_of_norm_le_const hh
    have ge : Integrable (fun x => exp (t * g x)) P :=
      integrable_exp_mul_of_mem_Icc hg.aemeasurable (Filter.Eventually.of_forall gb)
    have hp : MeasurePreserving E (P.prod Q) (Measure.pi (fun _ : Fin (n+1) => P)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) i).symm
    rw [← hp.integral_comp' (fun x => exp (t * f x)), ← hp.integral_comp' f,
        integral_prod _ he, integral_prod _ hi]
    let C := exp ((n:ℝ)*d^2*t^2/8)
    refine (integral_mono he.integral_prod_left (ge.mul_const C) ?_).trans ?_
    · intro x
      change (∫ y, exp (t * F (x,y)) ∂Q) ≤ exp (t * g x) * C
      unfold C
      rw [← exp_add]
      apply ih (hFx x) (fun _ => hb _)
      intro k y z h
      apply hl (i.succAbove k)
      intro j hj
      change i.insertNth (α := fun _ => ℝ) x y j = i.insertNth (α := fun _ => ℝ) x z j
      by_cases hj' : j = i
      · simp [hj']
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj'
      simp only [Fin.insertNth_apply_succAbove]
      exact h l (fun e => hj (congrArg i.succAbove e))
    · rw [integral_mul_const]
      apply (mul_le_mul_of_nonneg_right (one_mgf (P := P) hg hd go t) (exp_pos _).le).trans
      rw [← exp_add]
      change exp (t * (∫ x, g x ∂P) + _ + _) ≤ exp (t * (∫ x, g x ∂P) + _)
      push_cast
      exact le_of_eq (by congr 1; ring)

/-- McDiarmid's lower tail, with the sharp constant in the exponent. -/
public theorem lower_tail {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : (Fin n → ℝ) → ℝ} {B d u : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hd : 0 ≤ d)
    (hl : ∀ (i : Fin n) (x y : Fin n → ℝ), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ d)
    (hu : 0 ≤ u) :
    (Measure.pi (fun _ : Fin n => P)).real {x | f x ≤
      (∫ z, f z ∂Measure.pi (fun _ : Fin n => P)) - u} ≤ Real.exp (-2*u^2 / (n*d^2)) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let a := ∫ x, f x ∂Q
  have h : HasSubgaussianMGF (fun x => a - f x) (n * ‖d‖₊ ^ 2 / 4) Q := by
    constructor
    · intro t
      refine integrable_exp_mul_of_mem_Icc (measurable_const.sub hf).aemeasurable
        (a := a - B) (b := a + B) ?_
      filter_upwards with x
      exact ⟨by linarith [(abs_le.mp (hb x)).2], by linarith [(abs_le.mp (hb x)).1]⟩
    · intro t
      unfold mgf
      have hmul (x) : exp (t * (a - f x)) = exp (t * a) * exp (-t * f x) := by
        rw [← exp_add]
        congr 1
        ring
      simp_rw [hmul]
      rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (product_mgf (P := P) hf hb hd hl (-t))
        (exp_pos (t*a)).le).trans
      rw [← exp_add]
      simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
        coe_nnNorm, norm_eq_abs, abs_of_nonneg hd, NNReal.coe_ofNat]
      unfold a Q
      exact le_of_eq (by congr 1; ring)
  have ht := h.measure_ge_le hu
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    coe_nnNorm, norm_eq_abs, abs_of_nonneg hd, NNReal.coe_ofNat] at ht
  have hset : {x | f x ≤ a - u} = {x | u ≤ a - f x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h' <;> linarith
  change Q.real {x | f x ≤ a - u} ≤ _
  rw [hset]
  apply ht.trans
  exact le_of_eq (by congr 1; simp only [div_eq_mul_inv, mul_inv_rev]; ring)
end OracleCount.Information
