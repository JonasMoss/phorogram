module

public import GeneralPilot.KernelMoment

/-! # The two centered pair kernels

`gram` carries the off-diagonal part of the realized loss and `dblK` the pair part of the
cross-validation score. Both one-variable means vanish, and both second moments are at most a
constant times the variance `colVar` of one centered column. -/

open MeasureTheory Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot.KerData

set_option linter.unusedSectionVars false

variable {α : Type*} [MeasurableSpace α] {μ P : Measure α} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure P] {φ u : α → ℝ} {F A D : ℝ} {K : α → α → ℝ}

theorem gram_comm (s t : α) : gram μ P K s t = gram μ P K t s := by
  simp only [gram, mul_comm]

theorem col_meas (h : KerData μ P φ F A D K) (t : α) : Measurable fun x => cenK P K x t :=
  h.cenK_meas.comp (measurable_id.prodMk measurable_const)

theorem gram_meas (h : KerData μ P φ F A D K) : Measurable (Function.uncurry (gram μ P K)) := by
  have : StronglyMeasurable fun z : (α × α) × α => cenK P K z.2 z.1.1 * cenK P K z.2 z.1.2 := by
    refine Measurable.stronglyMeasurable ?_
    exact (h.cenK_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (h.cenK_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact (this.integral_prod_right' (ν := μ)).measurable

/-- The bound on the squared norm of a centered column. -/
theorem gram_diag_nonneg (t : α) : 0 ≤ gram μ P K t t :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem gram_diag_le (h : KerData μ P φ F A D K) :
    ∀ᵐ t ∂P, gram μ P K t t ≤ 2 * D + 2 * (A * ∫ x, φ x ^ 2 ∂μ) := by
  filter_upwards [h.col_ae] with t ht
  simpa only [gram, ← sq] using ht.2.2

theorem gram_diag_memLp (h : KerData μ P φ F A D K) : MemLp (fun t => gram μ P K t t) 2 P := by
  refine MemLp.of_bound (h.gram_meas.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
    (2 * D + 2 * (A * ∫ x, φ x ^ 2 ∂μ)) ?_
  filter_upwards [h.gram_diag_le] with t ht
  rwa [Real.norm_of_nonneg (gram_diag_nonneg t)]

/-- The fourth moment of a centered column. This is where the column bound enters. -/
theorem gram_diag_sq (h : KerData μ P φ F A D K) :
    ∫ t, gram μ P K t t ^ 2 ∂P ≤ (2 * D + 2 * (A * ∫ x, φ x ^ 2 ∂μ)) * colVar μ P K := by
  rw [← h.colVar_eq, ← integral_const_mul]
  refine integral_mono_ae h.gram_diag_memLp.integrable_sq
    ((h.gram_diag_memLp.integrable one_le_two).const_mul _) ?_
  filter_upwards [h.gram_diag_le] with t ht
  rw [sq]
  exact mul_le_mul_of_nonneg_right ht (gram_diag_nonneg t)

theorem gram_memLp (h : KerData μ P φ F A D K) :
    MemLp (Function.uncurry (gram μ P K)) 2 (P.prod P) := by
  refine MemLp.of_bound h.gram_meas.aestronglyMeasurable
    (2 * D + 2 * (A * ∫ x, φ x ^ 2 ∂μ)) ?_
  have h1 : ∀ᵐ z ∂(P.prod P), _ := Measure.quasiMeasurePreserving_fst.ae h.col_ae
  have h2 : ∀ᵐ z ∂(P.prod P), _ := Measure.quasiMeasurePreserving_snd.ae h.col_ae
  filter_upwards [h1, h2] with z h1 h2
  refine (abs_integral_mul_le h1.2.1 h2.2.1).trans ?_
  linarith [h1.2.2, h2.2.2]

theorem gram_zero (h : KerData μ P φ F A D K) : ∀ᵐ t ∂P, ∫ s, gram μ P K s t ∂P = 0 := by
  filter_upwards [h.col_ae] with t ht
  exact h.cenK_inner_mean (h.col_meas t) ht.2.1

theorem gram_sq (h : KerData μ P φ F A D K) :
    ∫ z, gram μ P K z.1 z.2 ^ 2 ∂(P.prod P) ≤ F * A * colVar μ P K := by
  have hi : Integrable (fun z : α × α => gram μ P K z.1 z.2 ^ 2) (P.prod P) :=
    h.gram_memLp.integrable_sq
  rw [integral_prod_symm _ hi, ← h.colVar_eq, ← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_right
    ((h.gram_diag_memLp.integrable one_le_two).const_mul _) ?_
  filter_upwards [h.col_ae] with t ht
  have := h.cenK_inner_sq (h.col_meas t) ht.2.1
  simpa only [gram, ← sq] using this

/-! ### The kernel centered in both variables -/

theorem PP_le (h : KerData μ P φ F A D K) : P.prod P ≤ ENNReal.ofReal F • μ.prod P := by
  have : P.prod P ≤ (ENNReal.ofReal F • μ).prod P := by
    have := h.law_le
    gcongr
  rwa [Measure.prod_smul_left] at this

theorem cenK_memLp_PP (h : KerData μ P φ F A D K) :
    MemLp (Function.uncurry (cenK P K)) 2 (P.prod P) :=
  h.cenK_memLp.of_measure_le_smul ENNReal.ofReal_ne_top h.PP_le

/-- The same kernel with the observation as the first variable. -/
theorem cenK_swap_memLp (h : KerData μ P φ F A D K) :
    MemLp (Function.uncurry fun t x => cenK P K x t) 2 (P.prod P) :=
  h.cenK_memLp_PP.comp_measurePreserving Measure.measurePreserving_swap

theorem cenK_swap_meas (h : KerData μ P φ F A D K) :
    Measurable (Function.uncurry fun t x => cenK P K x t) := h.cenK_meas.comp measurable_swap

theorem dblK_memLp (h : KerData μ P φ F A D K) :
    MemLp (Function.uncurry (dblK P K)) 2 (P.prod P) :=
  (sec_cen_memLp h.cenK_swap_meas h.cenK_swap_memLp).comp_measurePreserving
    Measure.measurePreserving_swap

theorem dblK_zero (h : KerData μ P φ F A D K) : ∀ᵐ t ∂P, ∫ x, dblK P K x t ∂P = 0 :=
  sec_cen_zero h.cenK_swap_memLp

theorem dblK_zero' (h : KerData μ P φ F A D K) : ∀ᵐ x ∂P, ∫ t, dblK P K x t ∂P = 0 := by
  have hz : ∀ᵐ x ∂P, ∫ t, cenK P K x t ∂P = 0 := h.law_ac (sec_cen_zero h.memLp_K)
  have hi : Integrable (Function.uncurry (cenK P K)) (P.prod P) :=
    h.cenK_memLp_PP.integrable one_le_two
  have h0 : ∫ t, ∫ y, cenK P K y t ∂P ∂P = 0 := by
    rw [← integral_integral_swap hi]
    exact integral_eq_zero_of_ae hz
  filter_upwards [hz, sec_memLp h.cenK_memLp_PP] with x hx hx'
  have h2 : Integrable (fun t => ∫ y, cenK P K y t ∂P) P := hi.integral_prod_right
  unfold dblK
  rw [integral_sub (hx'.integrable one_le_two) h2, hx, h0, sub_zero]

theorem dblK_sq (h : KerData μ P φ F A D K) :
    ∫ z, dblK P K z.1 z.2 ^ 2 ∂(P.prod P) ≤ F * colVar μ P K := by
  have h1 := sec_cen_sq h.cenK_swap_meas h.cenK_swap_memLp
  have h2 : ∫ z, dblK P K z.1 z.2 ^ 2 ∂(P.prod P) =
      ∫ z : α × α, dblK P K z.2 z.1 ^ 2 ∂(P.prod P) :=
    (integral_prod_swap (μ := P) (ν := P) fun z : α × α => dblK P K z.1 z.2 ^ 2).symm
  have h3 : ∫ z : α × α, cenK P K z.2 z.1 ^ 2 ∂(P.prod P) =
      ∫ z, cenK P K z.1 z.2 ^ 2 ∂(P.prod P) :=
    integral_prod_swap (μ := P) (ν := P) fun z : α × α => cenK P K z.1 z.2 ^ 2
  have h4 := integral_mono_measure h.PP_le (Filter.Eventually.of_forall fun z : α × α =>
    sq_nonneg (cenK P K z.1 z.2))
    (h.cenK_memLp.integrable_sq.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal h.F_nonneg, smul_eq_mul] at h4
  rw [h2]
  exact (h1.trans_eq h3).trans h4

end OracleCount.GeneralPilot.KerData
