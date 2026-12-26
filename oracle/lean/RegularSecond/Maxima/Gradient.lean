module

public import RegularSecond.Maxima.Diag
public import RegularSecond.Maxima.Concentration

/-! # Gradients of the forms, and moving from a nearby point

With high probability $|2Aw+b|\le 11/2$. The form is quadratic, so its increment from w to a nearby
point is controlled by the gradient at w alone. No Lipschitz extension is needed. -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Maxima

variable {κ : Type*} [Fintype κ]

/-- The Euclidean norm of a coordinate vector. -/
def nrm (v : κ → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

theorem nrm_nonneg (v : κ → ℝ) : 0 ≤ nrm v := norm_nonneg _

theorem nrm_sq (v : κ → ℝ) : nrm v ^ 2 = v ⬝ᵥ v := by
  rw [nrm, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, pow_two]

theorem nrm_add (u v : κ → ℝ) : nrm (u + v) ≤ nrm u + nrm v := by
  rw [nrm, WithLp.toLp_add]; exact norm_add_le _ _

theorem dot_le (u v : κ → ℝ) : u ⬝ᵥ v ≤ nrm u * nrm v := by
  have := real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  simpa [nrm, PiLp.inner_apply, dotProduct, mul_comm] using this

theorem nrm_mulVec {A : Matrix κ κ ℝ} {q : ℝ} (hA : OpBound A q) (v : κ → ℝ) :
    nrm (A *ᵥ v) ≤ q * nrm v := by
  rw [opBound_iff] at hA
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hA.1 (nrm_nonneg v)) |>.2
  rw [mul_pow, nrm_sq, nrm_sq]; exact hA.2 v

theorem continuous_nrm : Continuous (nrm : (κ → ℝ) → ℝ) := by unfold nrm; fun_prop

theorem normal_map : (normalLaw κ).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ κ) :=
  map_pi_eq_stdGaussian

/-- Enlargement in coordinates. -/
theorem enlarge_coord {S : Set (κ → ℝ)} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r) :
    (normalLaw κ).real {w | ∀ a ∈ S, r ≤ nrm (w - a)} * (normalLaw κ).real S ≤
      exp (-(r ^ 2 / 5)) := by
  have hm : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) := by fun_prop
  have hS' : MeasurableSet ((WithLp.ofLp : EuclideanSpace ℝ κ → κ → ℝ) ⁻¹' S) :=
    (by fun_prop : Measurable (WithLp.ofLp : EuclideanSpace ℝ κ → κ → ℝ)) hS
  refine le_trans ?_ (enlarge _ hS' hr)
  rw [← normal_map]
  have e2 : (normalLaw κ).real S =
      ((normalLaw κ).map (WithLp.toLp 2)).real ((WithLp.ofLp : EuclideanSpace ℝ κ → κ → ℝ) ⁻¹' S) := by
    rw [map_measureReal_apply hm hS']; rfl
  have : IsProbabilityMeasure ((normalLaw κ).map (WithLp.toLp 2)) :=
    normal_map (κ := κ) ▸ inferInstance
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  refine le_trans (measureReal_mono ?_) (ENNReal.toReal_mono (measure_ne_top _ _)
    (Measure.le_map_apply hm.aemeasurable _))
  intro w hw a ha
  exact hw _ ha

theorem integral_dot_sq (a : κ → ℝ) :
    Integrable (fun w => (a ⬝ᵥ w) ^ 2) (normalLaw κ) ∧
      ∫ w, (a ⬝ᵥ w) ^ 2 ∂normalLaw κ = a ⬝ᵥ a := by
  have hm : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) := by fun_prop
  let L : StrongDual ℝ (EuclideanSpace ℝ κ) := innerSL ℝ (WithLp.toLp 2 a)
  have hL (w : κ → ℝ) : L (WithLp.toLp 2 w) = a ⬝ᵥ w := by
    simp [L, PiLp.inner_apply, dotProduct, mul_comm]
  have h2 : MemLp L 2 (stdGaussian (EuclideanSpace ℝ κ)) :=
    IsGaussian.memLp_dual _ L 2 (by norm_num)
  have hv := variance_dual_stdGaussian L
  rw [variance_of_integral_eq_zero L.continuous.aemeasurable (integral_strongDual_stdGaussian L),
    ← normal_map, integral_map hm.aemeasurable (by fun_prop)] at hv
  have hi := h2.integrable_sq
  rw [← normal_map, integrable_map_measure (by fun_prop) hm.aemeasurable] at hi
  simp only [Function.comp_def, hL] at hi hv
  refine ⟨hi, hv.trans ?_⟩
  rw [← nrm_sq, nrm, innerSL_apply_norm]

theorem integral_mulVec_sq (A : Matrix κ κ ℝ) :
    Integrable (fun w => nrm (A *ᵥ w) ^ 2) (normalLaw κ) ∧
      ∫ w, nrm (A *ᵥ w) ^ 2 ∂normalLaw κ = ∑ j, ∑ k, A j k * A j k := by
  have e (w : κ → ℝ) : nrm (A *ᵥ w) ^ 2 = ∑ j, (A j ⬝ᵥ w) ^ 2 := by
    rw [nrm_sq]; simp [dotProduct, mulVec, pow_two]
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun j _ => (integral_dot_sq (A j)).1, ?_⟩
  rw [integral_finsetSum _ fun j _ => (integral_dot_sq (A j)).1]
  exact Finset.sum_congr rfl fun j _ => (integral_dot_sq (A j)).2

/-- Large values of |Aw| are rare. -/
theorem mulVec_tail {A : Matrix κ κ ℝ} {q : ℝ} (hA : OpBound A q) {b : κ → ℝ} (hv : gVar A b ≤ 2)
    {r : ℝ} (hr : 0 < r) (hqr : q * r ≤ 1/2) :
    (normalLaw κ).real {w | 2 < nrm (A *ᵥ w)} ≤ 2 * exp (-(r ^ 2 / 5)) := by
  have hc : Continuous fun w => nrm (A *ᵥ w) :=
    continuous_nrm.comp (Continuous.matrix_mulVec continuous_const continuous_id)
  set S : Set (κ → ℝ) := {w | nrm (A *ᵥ w) ≤ 3/2}
  have hS : MeasurableSet S := measurableSet_le hc.measurable measurable_const
  have hb : 0 ≤ ∑ j, b j * b j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hE : ∫ w, nrm (A *ᵥ w) ^ 2 ∂normalLaw κ ≤ 1 := by
    rw [(integral_mulVec_sq A).2]; unfold gVar gCov at hv; linarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := normalLaw κ)
    (Filter.Eventually.of_forall fun w => sq_nonneg (nrm (A *ᵥ w))) (integral_mulVec_sq A).1 2
  have hP : 1/2 ≤ (normalLaw κ).real S := by
    have h1 := probReal_compl_eq_one_sub (μ := normalLaw κ) hS
    have h2 : (normalLaw κ).real Sᶜ ≤ (normalLaw κ).real {w | 2 ≤ nrm (A *ᵥ w) ^ 2} :=
      measureReal_mono fun w hw => by
        have : 3/2 < nrm (A *ᵥ w) := not_le.1 hw
        change 2 ≤ nrm (A *ᵥ w) ^ 2
        nlinarith
    linarith
  have hsub : {w | 2 < nrm (A *ᵥ w)} ⊆ {w | ∀ a ∈ S, r ≤ nrm (w - a)} := by
    intro w hw a ha
    by_contra h
    have h1 : nrm (A *ᵥ w) ≤ nrm (A *ᵥ (w - a)) + nrm (A *ᵥ a) := by
      have := nrm_add (A *ᵥ (w - a)) (A *ᵥ a)
      rwa [← mulVec_add, sub_add_cancel] at this
    have h2 := nrm_mulVec hA (w - a)
    have h3 := mul_le_mul_of_nonneg_left (not_le.1 h).le hA.1
    have h4 : nrm (A *ᵥ a) ≤ 3/2 := ha
    have h5 : 2 < nrm (A *ᵥ w) := hw
    linarith
  have h := enlarge_coord hS hr
  have h' := measureReal_mono (μ := normalLaw κ) hsub
  have h0 : 0 ≤ (normalLaw κ).real {w | 2 < nrm (A *ᵥ w)} := measureReal_nonneg
  nlinarith

/-- The increment of a form to a nearby point. -/
theorem form_step {A : Matrix κ κ ℝ} (hs : A.IsSymm) {q : ℝ} (hA : OpBound A q) {b : κ → ℝ}
    (hv : gVar A b ≤ 2) {r : ℝ} (hqr : q * r ≤ 1/2) {w a : κ → ℝ}
    (hw : nrm (A *ᵥ w) ≤ 2) (ha : nrm (w - a) ≤ r) : gForm A b a ≤ gForm A b w + 6 * r := by
  set d := a - w
  have hd : nrm d ≤ r := by
    have : d = -(w - a) := by simp [d]
    rw [this, nrm, WithLp.toLp_neg, norm_neg]; exact ha
  have hd0 := nrm_nonneg d
  have hb : nrm b ≤ 3/2 := by
    have : nrm b ^ 2 ≤ 2 := by
      rw [nrm_sq, dotProduct]
      have : 0 ≤ ∑ j, ∑ k, A j k * A j k :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _
      unfold gVar gCov at hv; linarith
    nlinarith [nrm_nonneg b]
  have e : gForm A b a = gForm A b w + 2 * (A *ᵥ w ⬝ᵥ d) + b ⬝ᵥ d + A *ᵥ d ⬝ᵥ d := by
    have ea : a = w + d := by simp [d]
    have h1 : w ⬝ᵥ A *ᵥ d = A *ᵥ w ⬝ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq]
    rw [gForm_eq, gForm_eq, ea, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_add, h1, dotProduct_comm d (A *ᵥ w), dotProduct_comm d (A *ᵥ d)]
    ring
  have t1 := dot_le (A *ᵥ w) d
  have t2 := dot_le b d
  have t3 := dot_le (A *ᵥ d) d
  have t4 := nrm_mulVec hA d
  have u1 : nrm (A *ᵥ w) * nrm d ≤ 2 * r := mul_le_mul hw hd hd0 (by norm_num)
  have u2 : nrm b * nrm d ≤ 3/2 * r := mul_le_mul hb hd hd0 (by norm_num)
  have u4 : nrm (A *ᵥ d) ≤ 1/2 := t4.trans ((mul_le_mul_of_nonneg_left hd hA.1).trans hqr)
  have u3 : nrm (A *ᵥ d) * nrm d ≤ 1/2 * r := mul_le_mul u4 hd hd0 (by norm_num)
  rw [e]; linarith

end OracleCount.RegularSecond.Maxima
