module

public import GeneralPilot.PairMoment

/-! # Kernels, their adjoints and their centered versions

A setting without intervals: μ is a probability measure, P = φ μ with 0 ≤ φ ≤ F, and K is a
kernel with columns of squared norm at most D in L²(μ). The mean of a column under P is `cen`,
the centered column is `cenK`. The two centered pair kernels of the cross-validation argument
are `gram` (inner products of centered columns) and `dblK` (K centered in both variables). -/

open MeasureTheory Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

set_option linter.unusedSectionVars false

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-! ### Centering in one variable -/

section Section
variable {ν : Measure β} [IsProbabilityMeasure ν] {P : Measure α} [IsProbabilityMeasure P]
  {G : β → α → ℝ}

theorem sec_memLp (hG : MemLp (Function.uncurry G) 2 (ν.prod P)) :
    ∀ᵐ x ∂ν, MemLp (G x) 2 P := by
  have h1 := hG.integrable_sq.prod_right_ae
  have h2 := hG.aestronglyMeasurable.prodMk_left
  filter_upwards [h1, h2] with x h1 h2
  exact (memLp_two_iff_integrable_sq h2).mpr h1

theorem sec_mean_memLp (hm : Measurable (Function.uncurry G))
    (hG : MemLp (Function.uncurry G) 2 (ν.prod P)) :
    MemLp (fun x => ∫ t, G x t ∂P) 2 ν := by
  have h0 : StronglyMeasurable fun x => ∫ t, G x t ∂P := hm.stronglyMeasurable.integral_prod_right
  refine (memLp_two_iff_integrable_sq h0.aestronglyMeasurable).mpr ?_
  refine hG.integrable_sq.integral_prod_left.mono' (h0.aestronglyMeasurable.pow 2) ?_
  filter_upwards [sec_memLp hG] with x hx
  have h := variance_nonneg (G x) P
  rw [variance_eq_sub hx] at h
  simp only [Pi.pow_apply] at h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [Function.uncurry_apply_pair] using sub_nonneg.mp h

theorem sec_cen_memLp (hm : Measurable (Function.uncurry G))
    (hG : MemLp (Function.uncurry G) 2 (ν.prod P)) :
    MemLp (Function.uncurry fun x t => G x t - ∫ s, G x s ∂P) 2 (ν.prod P) :=
  hG.sub ((sec_mean_memLp hm hG).comp_fst P)

theorem sec_cen_zero (hG : MemLp (Function.uncurry G) 2 (ν.prod P)) :
    ∀ᵐ x ∂ν, ∫ t, (G x t - ∫ s, G x s ∂P) ∂P = 0 := by
  filter_upwards [sec_memLp hG] with x hx
  rw [integral_sub (hx.integrable one_le_two) (integrable_const _)]
  simp

/-- Centering does not increase the second moment. -/
theorem sec_cen_sq (hm : Measurable (Function.uncurry G))
    (hG : MemLp (Function.uncurry G) 2 (ν.prod P)) :
    ∫ z, (G z.1 z.2 - ∫ s, G z.1 s ∂P) ^ 2 ∂(ν.prod P) ≤ ∫ z, G z.1 z.2 ^ 2 ∂(ν.prod P) := by
  have h1 : Integrable (fun z : β × α => (G z.1 z.2 - ∫ s, G z.1 s ∂P) ^ 2) (ν.prod P) :=
    (sec_cen_memLp hm hG).integrable_sq
  have h2 : Integrable (fun z : β × α => G z.1 z.2 ^ 2) (ν.prod P) := hG.integrable_sq
  rw [integral_prod _ h1, integral_prod _ h2]
  refine integral_mono_ae h1.integral_prod_left h2.integral_prod_left ?_
  filter_upwards [sec_memLp hG] with x hx
  have h3 := variance_eq_integral hx.aestronglyMeasurable.aemeasurable
  have h4 := variance_eq_sub hx
  simp only [Pi.pow_apply] at h4
  rw [← h3, h4]
  linarith [sq_nonneg (∫ t, G x t ∂P)]

end Section

/-! ### The setting -/

/-- The assumptions on the density φ and the kernel K. -/
structure KerData (μ P : Measure α) (φ : α → ℝ) (F A D : ℝ) (K : α → α → ℝ) : Prop where
  dens_meas : Measurable φ
  dens_nonneg : ∀ x, 0 ≤ φ x
  dens_le : ∀ x, φ x ≤ F
  law : P = μ.withDensity fun x => ENNReal.ofReal (φ x)
  A_nonneg : 0 ≤ A
  meas : Measurable (Function.uncurry K)
  op : ∫ x, (∫ t, K x t * φ t ∂μ) ^ 2 ∂μ ≤ A * ∫ x, φ x ^ 2 ∂μ
  adj : ∀ u : α → ℝ, MemLp u 2 μ →
    ∫ t, (∫ x, K x t * u x ∂μ) ^ 2 ∂μ ≤ A * ∫ x, u x ^ 2 ∂μ
  col_memLp : ∀ᵐ t ∂μ, MemLp (fun x => K x t) 2 μ
  col : ∀ᵐ t ∂μ, ∫ x, K x t ^ 2 ∂μ ≤ D

/-- The mean of the estimate. -/
def cen (P : Measure α) (K : α → α → ℝ) (x : α) : ℝ := ∫ t, K x t ∂P

/-- The centered kernel. -/
def cenK (P : Measure α) (K : α → α → ℝ) (x t : α) : ℝ := K x t - cen P K x

/-- The adjoint operator. -/
def tr (μ : Measure α) (K : α → α → ℝ) (u : α → ℝ) (t : α) : ℝ := ∫ x, K x t * u x ∂μ

/-- Inner products of centered columns. -/
def gram (μ P : Measure α) (K : α → α → ℝ) (s t : α) : ℝ :=
  ∫ x, cenK P K x s * cenK P K x t ∂μ

/-- K centered in both variables. -/
def dblK (P : Measure α) (K : α → α → ℝ) (x t : α) : ℝ :=
  cenK P K x t - ∫ y, cenK P K y t ∂P

/-- The variance of one centered column. -/
def colVar (μ P : Measure α) (K : α → α → ℝ) : ℝ := ∫ z, cenK P K z.1 z.2 ^ 2 ∂(μ.prod P)

namespace KerData
variable {μ P : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {φ u : α → ℝ}
  {F A D : ℝ} {K : α → α → ℝ}

theorem F_nonneg (h : KerData μ P φ F A D K) : 0 ≤ F := by
  obtain ⟨x⟩ := μ.nonempty_of_neZero
  exact (h.dens_nonneg x).trans (h.dens_le x)

theorem dens_memLp (h : KerData μ P φ F A D K) : MemLp φ 2 μ :=
  MemLp.of_bound h.dens_meas.aestronglyMeasurable F (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h.dens_nonneg x)]; exact h.dens_le x)

theorem integral_law (h : KerData μ P φ F A D K) (g : α → ℝ) :
    ∫ x, g x ∂P = ∫ x, g x * φ x ∂μ := by
  rw [h.law, integral_withDensity_eq_integral_toReal_smul h.dens_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (h.dens_nonneg x), smul_eq_mul, mul_comm]

theorem law_le (h : KerData μ P φ F A D K) : P ≤ ENNReal.ofReal F • μ := by
  rw [h.law, ← withDensity_const]
  exact withDensity_mono (Filter.Eventually.of_forall fun x =>
    ENNReal.ofReal_le_ofReal (h.dens_le x))

theorem law_ac (h : KerData μ P φ F A D K) : P ≪ μ := by
  rw [h.law]; exact withDensity_absolutelyContinuous _ _

theorem toP (h : KerData μ P φ F A D K) (hu : MemLp u 2 μ) : MemLp u 2 P :=
  hu.of_measure_le_smul ENNReal.ofReal_ne_top h.law_le

/-- Second moments under P are at most F times those under μ. -/
theorem integral_le (h : KerData μ P φ F A D K) {g : α → ℝ} (hg : Integrable g μ)
    (h0 : ∀ x, 0 ≤ g x) : ∫ x, g x ∂P ≤ F * ∫ x, g x ∂μ := by
  have h1 := integral_mono_measure h.law_le (Filter.Eventually.of_forall h0)
    (hg.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal h.F_nonneg, smul_eq_mul] at h1

theorem prod_law_le (h : KerData μ P φ F A D K) (ν : Measure α) [IsProbabilityMeasure ν] :
    ν.prod P ≤ ENNReal.ofReal F • ν.prod μ := by
  have : ν.prod P ≤ ν.prod (ENNReal.ofReal F • μ) := by
    have := h.law_le
    gcongr
  rwa [Measure.prod_smul_right] at this

/-! ### The kernel in L² -/

theorem memLp_mu (h : KerData μ P φ F A D K) : MemLp (Function.uncurry K) 2 (μ.prod μ) := by
  have hs := h.meas.aestronglyMeasurable (μ := μ.prod μ)
  refine (memLp_two_iff_integrable_sq hs).mpr ?_
  refine (integrable_prod_iff' (hs.pow 2)).mpr ⟨?_, ?_⟩
  · filter_upwards [h.col_memLp] with t ht
    exact ht.integrable_sq
  · refine Integrable.of_bound (C := D) ?_ ?_
    · exact ((h.meas.pow_const 2).norm.stronglyMeasurable.integral_prod_left'
        (μ := μ)).aestronglyMeasurable
    · filter_upwards [h.col] with t ht
      simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (sq_nonneg _), Pi.pow_apply]
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]

theorem memLp_K (h : KerData μ P φ F A D K) : MemLp (Function.uncurry K) 2 (μ.prod P) :=
  h.memLp_mu.of_measure_le_smul ENNReal.ofReal_ne_top (h.prod_law_le μ)

theorem cen_memLp (h : KerData μ P φ F A D K) : MemLp (cen P K) 2 μ :=
  sec_mean_memLp h.meas h.memLp_K

theorem cen_meas (h : KerData μ P φ F A D K) : Measurable (cen P K) :=
  (h.meas.stronglyMeasurable.integral_prod_right (ν := P)).measurable

theorem cen_sq (h : KerData μ P φ F A D K) :
    ∫ x, cen P K x ^ 2 ∂μ ≤ A * ∫ x, φ x ^ 2 ∂μ := by
  simpa only [cen, h.integral_law] using h.op

theorem cenK_meas (h : KerData μ P φ F A D K) : Measurable (Function.uncurry (cenK P K)) :=
  h.meas.sub (h.cen_meas.comp measurable_fst)

theorem cenK_memLp (h : KerData μ P φ F A D K) :
    MemLp (Function.uncurry (cenK P K)) 2 (μ.prod P) := sec_cen_memLp h.meas h.memLp_K

/-- Columns of K are in L², and the centered columns are bounded. -/
theorem col_ae (h : KerData μ P φ F A D K) : ∀ᵐ t ∂P, MemLp (fun x => K x t) 2 μ ∧
    MemLp (fun x => cenK P K x t) 2 μ ∧
    ∫ x, cenK P K x t ^ 2 ∂μ ≤ 2 * D + 2 * (A * ∫ x, φ x ^ 2 ∂μ) := by
  filter_upwards [h.law_ac h.col_memLp, h.law_ac h.col] with t h1 h2
  have h3 : MemLp (fun x => cenK P K x t) 2 μ := h1.sub h.cen_memLp
  refine ⟨h1, h3, ?_⟩
  have h4 : ∫ x, cenK P K x t ^ 2 ∂μ ≤ ∫ x, (2 * K x t ^ 2 + 2 * cen P K x ^ 2) ∂μ := by
    refine integral_mono h3.integrable_sq ((h1.integrable_sq.const_mul 2).add
      (h.cen_memLp.integrable_sq.const_mul 2)) fun x => ?_
    simp only [cenK]
    nlinarith [sq_nonneg (K x t + cen P K x)]
  rw [integral_add (h1.integrable_sq.const_mul 2) (h.cen_memLp.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at h4
  linarith [h.cen_sq]

theorem colVar_nonneg : 0 ≤ colVar μ P K := integral_nonneg fun _ => sq_nonneg _

theorem colVar_eq (h : KerData μ P φ F A D K) : ∫ t, gram μ P K t t ∂P = colVar μ P K := by
  have h1 : Integrable (fun z : α × α => cenK P K z.1 z.2 ^ 2) (μ.prod P) :=
    h.cenK_memLp.integrable_sq
  rw [colVar, integral_prod_symm _ h1]
  simp only [gram, ← sq]

theorem colVar_le (h : KerData μ P φ F A D K) : colVar μ P K ≤ D := by
  refine (sec_cen_sq h.meas h.memLp_K).trans ?_
  have h1 : Integrable (fun z : α × α => K z.1 z.2 ^ 2) (μ.prod P) := h.memLp_K.integrable_sq
  rw [integral_prod_symm _ h1]
  refine (integral_mono_ae h1.integral_prod_right (integrable_const D)
    (h.law_ac h.col)).trans_eq ?_
  simp

/-! ### The adjoint -/

theorem tr_meas (h : KerData μ P φ F A D K) (hu : Measurable u) : Measurable (tr μ K u) :=
  ((h.meas.mul (hu.comp measurable_fst)).stronglyMeasurable.integral_prod_left'
    (μ := μ)).measurable

theorem abs_integral_mul_le {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ (∫ x, a x ^ 2 ∂μ + ∫ x, b x ^ 2 ∂μ) / 2 := by
  rw [← integral_add ha.integrable_sq hb.integrable_sq, ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono (ha.integrable_mul hb).abs
    ((ha.integrable_sq.add hb.integrable_sq).div_const 2) fun x => ?_)
  dsimp only
  rw [abs_mul, ← sq_abs (a x), ← sq_abs (b x)]
  linarith [two_mul_le_add_sq |a x| |b x|]

theorem tr_memLp (h : KerData μ P φ F A D K) (hm : Measurable u) (hu : MemLp u 2 μ) :
    MemLp (tr μ K u) 2 μ := by
  refine MemLp.of_bound (h.tr_meas hm).aestronglyMeasurable ((D + ∫ x, u x ^ 2 ∂μ) / 2) ?_
  filter_upwards [h.col_memLp, h.col] with t h1 h2
  exact (abs_integral_mul_le h1 hu).trans (by linarith)

/-- The second moment of the adjoint at an observation. -/
theorem tr_sq (h : KerData μ P φ F A D K) (hm : Measurable u) (hu : MemLp u 2 μ) :
    ∫ t, tr μ K u t ^ 2 ∂P ≤ F * A * ∫ x, u x ^ 2 ∂μ := by
  refine (h.integral_le (h.tr_memLp hm hu).integrable_sq fun _ => sq_nonneg _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.adj u hu) h.F_nonneg

/-- The mean of the adjoint at an observation is an inner product with the mean of K. -/
theorem tr_mean (h : KerData μ P φ F A D K) (hu : MemLp u 2 μ) :
    ∫ t, tr μ K u t ∂P = ∫ x, cen P K x * u x ∂μ := by
  have hi : Integrable (Function.uncurry fun x t => K x t * u x) (μ.prod P) :=
    h.memLp_K.integrable_mul (hu.comp_fst P)
  have := integral_integral_swap hi
  simp only [tr, cen]
  rw [← this]
  simp only [integral_mul_const]

/-- Inner products with a centered column. -/
theorem cenK_inner (h : KerData μ P φ F A D K) (hu : MemLp u 2 μ) :
    ∀ᵐ t ∂P, ∫ x, cenK P K x t * u x ∂μ = tr μ K u t - ∫ s, tr μ K u s ∂P := by
  filter_upwards [h.col_ae] with t ht
  have h1 : Integrable (fun x => K x t * u x) μ := ht.1.integrable_mul hu
  have h2 : Integrable (fun x => cen P K x * u x) μ := h.cen_memLp.integrable_mul hu
  rw [h.tr_mean hu, tr, ← integral_sub h1 h2]
  simp only [cenK, sub_mul]

theorem cenK_inner_mean (h : KerData μ P φ F A D K) (hm : Measurable u) (hu : MemLp u 2 μ) :
    ∫ t, (∫ x, cenK P K x t * u x ∂μ) ∂P = 0 := by
  rw [integral_congr_ae (h.cenK_inner hu),
    integral_sub ((h.toP (h.tr_memLp hm hu)).integrable one_le_two) (integrable_const _)]
  simp

theorem cenK_inner_sq (h : KerData μ P φ F A D K) (hm : Measurable u) (hu : MemLp u 2 μ) :
    ∫ t, (∫ x, cenK P K x t * u x ∂μ) ^ 2 ∂P ≤ F * A * ∫ x, u x ^ 2 ∂μ := by
  have h1 := h.toP (h.tr_memLp hm hu)
  have h2 : ∫ t, (∫ x, cenK P K x t * u x ∂μ) ^ 2 ∂P = Var[tr μ K u; P] := by
    rw [variance_eq_integral h1.aestronglyMeasurable.aemeasurable]
    refine integral_congr_ae ?_
    filter_upwards [h.cenK_inner hu] with t ht
    simp only [ht]
  rw [h2, variance_eq_sub h1]
  simp only [Pi.pow_apply]
  linarith [h.tr_sq hm hu, sq_nonneg (∫ t, tr μ K u t ∂P)]

end KerData
end OracleCount.GeneralPilot
