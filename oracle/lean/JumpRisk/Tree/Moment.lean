module

public import JumpRisk.Interface

/-! # Moments of sample means

`emp Y φ` is the mean of φ over the sample Y. Its variance is at most ∫φ²/m, and sums of bounded
centred terms have the exponential moment exp(m ∫φ²). -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {ι : Type*} [Fintype ι] {P : Measure ℝ} [IsProbabilityMeasure P] {φ : ℝ → ℝ} {B : ℝ}

/-- The mean of φ over the sample. -/
def emp (Y : ι → ℝ) (φ : ℝ → ℝ) : ℝ := (∑ i, φ (Y i)) / Fintype.card ι

theorem abs_emp_le (hB : 0 ≤ B) (h : ∀ x, |φ x| ≤ B) (Y : ι → ℝ) : |emp Y φ| ≤ B := by
  rw [emp, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => h (Y i)).trans_eq ?_
  simp [mul_comm]

theorem measurable_emp {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ι → ℝ} {φ : Ω → ℝ → ℝ}
    (hY : Measurable Y) (hφ : Measurable (Function.uncurry φ)) :
    Measurable fun ω => emp (Y ω) (φ ω) := by
  unfold emp
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  exact hφ.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hY))

theorem integrable_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Ω → ℝ} (hF : Measurable F) (h : ∀ x, |F x| ≤ B) : Integrable F μ :=
  .of_bound hF.aestronglyMeasurable B (ae_of_all _ h)

/-- The mean of a sample mean. -/
theorem emp_mean [Nonempty ι] (hφ : Measurable φ) (h : ∀ x, |φ x| ≤ B) :
    ∫ Y : ι → ℝ, emp Y φ ∂Measure.pi (fun _ => P) = ∫ x, φ x ∂P := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : ∀ i : ι, ∫ Y : ι → ℝ, φ (Y i) ∂(Measure.pi fun _ => P) = ∫ x, φ x ∂P := fun i =>
    integral_comp_eval (μ := fun _ : ι => P) hφ.aestronglyMeasurable
  simp only [emp]
  rw [integral_div, integral_finsetSum _ fun i _ => (integrable_bdd
    (F := fun Y : ι → ℝ => φ (Y i)) (hφ.comp (measurable_pi_apply i)) fun Y => h (Y i))]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The variance of a sample mean.** -/
theorem emp_var [Nonempty ι] (hφ : Measurable φ) (h : ∀ x, |φ x| ≤ B) :
    ∫ Y : ι → ℝ, (emp Y φ - ∫ x, φ x ∂P) ^ 2 ∂Measure.pi (fun _ => P) ≤
      (∫ x, φ x ^ 2 ∂P) / Fintype.card ι := by
  have hL : MemLp φ 2 P := .of_bound hφ.aestronglyMeasurable B (ae_of_all _ h)
  have hv := variance_sum_pi (μ := fun _ : ι => P) (X := fun _ => φ) fun _ => hL
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm : ∀ i : ι, Integrable (fun Y : ι → ℝ => φ (Y i)) (Measure.pi fun _ => P) := fun i =>
    integrable_bdd (hφ.comp (measurable_pi_apply i)) fun Y => h (Y i)
  have hE : ∫ Y : ι → ℝ, (∑ i, fun Y : ι → ℝ => φ (Y i)) Y ∂(Measure.pi fun _ => P) =
      Fintype.card ι * ∫ x, φ x ∂P := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => hm i]
    have : ∀ i : ι, ∫ Y : ι → ℝ, φ (Y i) ∂(Measure.pi fun _ => P) = ∫ x, φ x ∂P := fun i =>
      integral_comp_eval (μ := fun _ : ι => P) hφ.aestronglyMeasurable
    simp [this]
  have hS : Measurable (∑ i, fun Y : ι → ℝ => φ (Y i)) := by
    rw [show (∑ i, fun Y : ι → ℝ => φ (Y i)) = fun Y => ∑ i, φ (Y i) by ext; simp]
    exact Finset.measurable_fun_sum _ fun i _ => hφ.comp (measurable_pi_apply i)
  rw [variance_eq_integral hS.aemeasurable, hE] at hv
  have he (Y : ι → ℝ) : (emp Y φ - ∫ x, φ x ∂P) ^ 2 =
      ((∑ i, fun Y : ι → ℝ => φ (Y i)) Y - Fintype.card ι * ∫ x, φ x ∂P) ^ 2 /
        (Fintype.card ι:ℝ) ^ 2 := by
    rw [emp, ← div_pow, Finset.sum_apply]
    congr 1
    field_simp
  simp only [he]
  rw [integral_div, hv]
  have h3 : Var[φ; P] ≤ ∫ x, φ x ^ 2 ∂P := by
    rw [variance_eq_sub hL]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ x, φ x ∂P)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ (Fintype.card ι:ℝ) ^ 2)]

/-- **The exponential moment** of a sum of bounded centred terms. -/
theorem exp_moment (hφ : Measurable φ) (h : ∀ x, |φ x| ≤ 1/2) :
    ∫ Y : ι → ℝ, Real.exp (∑ i, (φ (Y i) - ∫ x, φ x ∂P)) ∂Measure.pi (fun _ => P) ≤
      Real.exp (Fintype.card ι * ∫ x, φ x ^ 2 ∂P) := by
  set p := ∫ x, φ x ∂P
  have hi : Integrable φ P := integrable_bdd hφ h
  have hp : |p| ≤ 1/2 := by
    have h0 : ∀ x, ‖φ x‖ ≤ 1/2 := h
    simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ h0)
  have hL : MemLp φ 2 P := .of_bound hφ.aestronglyMeasurable _ (ae_of_all _ h)
  have h1 : ∀ x, Real.exp (φ x - p) ≤ 1 + (φ x - p) + (φ x - p) ^ 2 := fun x => by
    have hx : |φ x - p| ≤ 1 := (abs_sub _ _).trans (by linarith [h x])
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2]
  have i1 : Integrable (fun x => φ x - p) P := hi.sub (integrable_const _)
  have i2 : Integrable (fun x => (φ x - p) ^ 2) P := (hL.sub (memLp_const p)).integrable_sq
  have h2 : ∫ x, Real.exp (φ x - p) ∂P ≤ Real.exp (∫ x, φ x ^ 2 ∂P) := by
    calc _ ≤ ∫ x, (1 + (φ x - p) + (φ x - p) ^ 2) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
            (((integrable_const _).add i1).add i2) (ae_of_all _ h1)
      _ = 1 + ∫ x, (φ x - p) ^ 2 ∂P := by
          have e1 := integral_add ((integrable_const (μ := P) (1:ℝ)).add i1) i2
          have e2 := integral_add (integrable_const (μ := P) (1:ℝ)) i1
          simp only [Pi.add_apply] at e1
          rw [e1, e2, integral_sub hi (integrable_const _)]
          simp [p]
      _ ≤ 1 + ∫ x, φ x ^ 2 ∂P := by
          have e1 := variance_eq_sub hL
          rw [variance_eq_integral hφ.aemeasurable] at e1
          simp only [Pi.pow_apply] at e1
          linarith [sq_nonneg (∫ x, φ x ∂P)]
      _ ≤ _ := by linarith [Real.add_one_le_exp (∫ x, φ x ^ 2 ∂P)]
  simp only [Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x => Real.exp (φ x - p)), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) h2 _

end OracleCount.JumpRisk
