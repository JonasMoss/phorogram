module

public import KernelPilot.Bias
public import TailCounts.Chains
public import Mathlib.Probability.Moments.Variance

/-! # Integrated squared error of the Gaussian kernel estimate -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount

/-- The Gaussian kernel estimate g_b(x) = n⁻¹ Σ_k K_b(x - X_k). -/
def gaussPilot {n : ℕ} (b : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ k, gaussKernel b (x - X k)) / n

theorem gaussPilot_continuous {n : ℕ} (b : ℝ) (X : Fin n → ℝ) : Continuous (gaussPilot b X) := by
  have := gaussKernel_continuous b
  unfold gaussPilot
  fun_prop

theorem gaussPilot_memLp {n : ℕ} {b : ℝ} (hb : 0 < b) (X : Fin n → ℝ) :
    MemLp (gaussPilot b X) 2 volume := by
  have h1 : MemLp (gaussKernel b) 2 volume :=
    (memLp_two_iff_integrable_sq (gaussKernel_continuous b).aestronglyMeasurable).mpr
      (gaussKernel_sq_integrable hb)
  have h2 : MemLp (fun x => ∑ k, gaussKernel b (x - X k)) 2 volume :=
    memLp_finsetSum _ fun k _ => h1.comp_measurePreserving (measurePreserving_sub_right volume (X k))
  have h3 := h2.mul_const (n : ℝ)⁻¹
  simp only [← div_eq_mul_inv] at h3
  exact h3

theorem integral_tailLaw {f : ℝ → ℝ} (hf : SquareDensity f) (φ : ℝ → ℝ) :
    ∫ y, φ y ∂tailLaw f = ∫ y, φ y * f y := by
  unfold tailLaw
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.integrable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (hf.nonneg y), smul_eq_mul, mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X : Fin n → Ω → ℝ} {f f' : ℝ → ℝ} {A a b : ℝ}

/-- Mean squared error at one point: squared bias plus at most n⁻¹ ∫ K_b(x-y)² f(y) dy. -/
theorem point_risk (hf : SquareDensity f) (hn : 0 < n) (hb : 0 < b) (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (hlaw : ∀ k, P.map (X k) = tailLaw f) (x : ℝ) :
    ∫⁻ w, ‖gaussPilot b (fun k => X k w) x - f x‖ₑ ^ 2 ∂P ≤
      ‖(∫ y, gaussKernel b (x - y) * f y) - f x‖ₑ ^ 2 +
        ENNReal.ofReal (1 / n * ∫ y, gaussKernel b (x - y) ^ 2 * f y) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : Continuous fun y => gaussKernel b (x - y) :=
    (gaussKernel_continuous b).comp (continuous_const.sub continuous_id)
  let Z : Fin n → Ω → ℝ := fun k w => gaussKernel b (x - X k w)
  have hZm (k) : Measurable (Z k) := hK.measurable.comp (hX k)
  have hZ (k) : MemLp (Z k) 2 P := by
    refine MemLp.of_bound (hZm k).aestronglyMeasurable (1 / (b * √(2 * Real.pi)))
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hb.le _)]
    exact gaussKernel_le hb.le _
  have hZi (k) : ∫ w, Z k w ∂P = ∫ y, gaussKernel b (x - y) * f y := by
    rw [← integral_tailLaw hf, ← hlaw k, integral_map (hX k).aemeasurable hK.aestronglyMeasurable]
  have hZs (k) : ∫ w, Z k w ^ 2 ∂P = ∫ y, gaussKernel b (x - y) ^ 2 * f y := by
    rw [← integral_tailLaw hf, ← hlaw k,
      integral_map (φ := X k) (f := fun y => gaussKernel b (x - y) ^ 2) (hX k).aemeasurable
        (hK.pow 2).aestronglyMeasurable]
  set m := ∫ y, gaussKernel b (x - y) * f y
  set v := ∫ y, gaussKernel b (x - y) ^ 2 * f y
  let S : Ω → ℝ := fun w => (n : ℝ)⁻¹ * ∑ k, Z k w
  have hS : MemLp S 2 P := (memLp_finsetSum _ fun k _ => hZ k).const_mul _
  have hSi : ∫ w, S w ∂P = m := by
    simp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hZ k).integrable (by norm_num)]
    simp_rw [hZi]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  have hvar : variance S P ≤ 1 / n * v := by
    simp only [S]
    rw [variance_const_mul, show (fun w => ∑ k, Z k w) = ∑ k, Z k by ext w; simp,
      IndepFun.variance_sum (fun k _ => hZ k) fun i _ j _ hij =>
        (hind.indepFun hij).comp hK.measurable hK.measurable]
    have h1 : ∑ k, variance (Z k) P ≤ ∑ _k : Fin n, v := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine (variance_le_expectation_sq (hZm k).aestronglyMeasurable).trans_eq ?_
      rw [← hZs k]; rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    calc _ ≤ (n : ℝ)⁻¹ ^ 2 * (n * v) := by gcongr
      _ = _ := by field_simp
  have hD : MemLp (fun w => S w - f x) 2 P := hS.sub (memLp_const _)
  have hrisk : ∫ w, (S w - f x) ^ 2 ∂P ≤ (m - f x) ^ 2 + 1 / n * v := by
    have h1 := variance_eq_sub hD
    rw [variance_sub_const hS.aestronglyMeasurable] at h1
    simp only [Pi.pow_apply] at h1
    rw [integral_sub (hS.integrable (by norm_num)) (integrable_const _), hSi] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    linarith
  have hv0 : 0 ≤ v := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hf.nonneg y)
  have hG (w) : gaussPilot b (fun k => X k w) x = S w := by
    simp only [gaussPilot, S, Z]; rw [div_eq_inv_mul]
  simp_rw [hG, enorm_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hD.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hrisk

/-- The variance term integrates to 1/(2√π n b). -/
theorem variance_term (hf : SquareDensity f) (hn : 0 < n) (hb : 0 < b) :
    ∫⁻ x, ENNReal.ofReal (1 / n * ∫ y, gaussKernel b (x - y) ^ 2 * f y) =
      ENNReal.ofReal (1 / (2 * √Real.pi * n * b)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK := gaussKernel_continuous b
  have hi (x : ℝ) : Integrable fun y => gaussKernel b (x - y) ^ 2 * f y := by
    refine hf.integrable.bdd_mul (c := (1 / (b * √(2 * Real.pi))) ^ 2)
      ((hK.comp (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (gaussKernel_nonneg hb.le _) (gaussKernel_le hb.le _) 2
  have h1 (x : ℝ) : ENNReal.ofReal (1 / n * ∫ y, gaussKernel b (x - y) ^ 2 * f y) =
      ENNReal.ofReal (1 / n) *
        ∫⁻ y, ENNReal.ofReal (gaussKernel b (x - y) ^ 2) * ENNReal.ofReal (f y) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal (hi x)
      (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (hf.nonneg y))]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  have hm : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (gaussKernel b (p.1 - p.2) ^ 2) * ENNReal.ofReal (f p.2))
      (volume.prod volume) := by
    have : Continuous fun p : ℝ × ℝ => gaussKernel b (p.1 - p.2) ^ 2 := by fun_prop
    exact this.measurable.ennreal_ofReal.aemeasurable.mul
      hf.integrable.aemeasurable.ennreal_ofReal.comp_snd
  simp_rw [h1]
  rw [lintegral_const_mul'' _ hm.lintegral_prod_right', lintegral_lintegral_swap hm]
  have h2 (y : ℝ) : ∫⁻ x, ENNReal.ofReal (gaussKernel b (x - y) ^ 2) * ENNReal.ofReal (f y) =
      ENNReal.ofReal (1 / (2 * √Real.pi * b)) * ENNReal.ofReal (f y) := by
    have : Continuous fun x : ℝ => gaussKernel b (x - y) ^ 2 := by fun_prop
    rw [lintegral_mul_const _ this.measurable.ennreal_ofReal,
      lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (gaussKernel b x ^ 2)) y,
      ← ofReal_integral_eq_lintegral_ofReal (gaussKernel_sq_integrable hb)
        (ae_of_all _ fun _ => sq_nonneg _), gaussKernel_sq_integral hb]
  simp_rw [h2]
  rw [lintegral_const_mul'' _ hf.integrable.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg), hf.total,
    ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **Risk of the Gaussian kernel estimate**, as a double integral with values in [0,∞]. -/
theorem gauss_risk_lintegral (hf : SquareDensity f) (hc : ModulusClass f f' A a) (ha : 0 < a)
    (ha1 : a ≤ 1) (hn : 0 < n) (hb : 0 < b) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, P.map (X k) = tailLaw f) :
    ∫⁻ w, (∫⁻ x, ‖gaussPilot b (fun k => X k w) x - f x‖ₑ ^ 2) ∂P ≤
      ENNReal.ofReal (4 ^ a / 4 * A ^ 2 * b ^ (2 + 2 * a) + 1 / (2 * √Real.pi * n * b)) := by
  have hm : Measurable fun p : Ω × ℝ => ‖gaussPilot b (fun k => X k p.1) p.2 - f p.2‖ₑ ^ 2 := by
    have h1 := (gaussKernel_continuous b).measurable
    have h2 := hc.continuous.measurable
    have h3 : Measurable fun p : Ω × ℝ => gaussPilot b (fun k => X k p.1) p.2 := by
      unfold gaussPilot
      exact (Finset.measurable_fun_sum _ fun k _ =>
        h1.comp (measurable_snd.sub ((hX k).comp measurable_fst))).div_const _
    exact (h3.sub (h2.comp measurable_snd)).eNorm.pow_const 2
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine (lintegral_mono fun x => point_risk hf hn hb hX hind hlaw x).trans ?_
  have hsm : Measurable fun x => ‖(∫ y, gaussKernel b (x - y) * f y) - f x‖ₑ ^ 2 := by
    have h1 : StronglyMeasurable fun x => ∫ y, gaussKernel b (x - y) * f y := by
      have h2 := hc.continuous
      have h3 := gaussKernel_continuous b
      have : Continuous fun p : ℝ × ℝ => gaussKernel b (p.1 - p.2) * f p.2 := by fun_prop
      exact this.stronglyMeasurable.integral_prod_right'
    exact (h1.measurable.sub hc.continuous.measurable).eNorm.pow_const 2
  rw [lintegral_add_left hsm, variance_term hf hn hb, ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  exact hc.bias hf.integrable ha ha1 hb

/-- **Risk of the Gaussian kernel estimate.** Let X_1,…,X_n be iid from f, where f and f' are square
integrable and ‖f'(·+h) - f'‖₂ ≤ A|h|^a with 0 < a ≤ 1. Then for each b > 0
E ∫ (g_b - f)² ≤ 4^{a-1} A² b^{2+2a} + 1/(2√π n b). -/
theorem gauss_risk (hf : SquareDensity f) (hc : ModulusClass f f' A a) (ha : 0 < a)
    (ha1 : a ≤ 1) (hn : 0 < n) (hb : 0 < b) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, P.map (X k) = tailLaw f) :
    Integrable (fun w => ∫ x, (gaussPilot b (fun k => X k w) x - f x) ^ 2) P ∧
      ∫ w, (∫ x, (gaussPilot b (fun k => X k w) x - f x) ^ 2) ∂P ≤
        4 ^ a / 4 * A ^ 2 * b ^ (2 + 2 * a) + 1 / (2 * √Real.pi * n * b) := by
  have hr := gauss_risk_lintegral hf hc ha ha1 hn hb hX hind hlaw
  have hfL : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf.integrable.aestronglyMeasurable).mpr hf.sq
  have hsq (w) : Integrable fun x => (gaussPilot b (fun k => X k w) x - f x) ^ 2 :=
    ((gaussPilot_memLp hb _).sub hfL).integrable_sq
  have he (w) : ∫ x, (gaussPilot b (fun k => X k w) x - f x) ^ 2 =
      (∫⁻ x, ‖gaussPilot b (fun k => X k w) x - f x‖ₑ ^ 2).toReal := by
    simp_rw [enorm_sq]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hsq w).aestronglyMeasurable]
  have hm : Measurable fun w => ∫⁻ x, ‖gaussPilot b (fun k => X k w) x - f x‖ₑ ^ 2 := by
    have h1 := (gaussKernel_continuous b).measurable
    have h2 := hc.continuous.measurable
    have h3 : Measurable fun p : Ω × ℝ => gaussPilot b (fun k => X k p.1) p.2 := by
      unfold gaussPilot
      exact (Finset.measurable_fun_sum _ fun k _ =>
        h1.comp (measurable_snd.sub ((hX k).comp measurable_fst))).div_const _
    exact ((h3.sub (h2.comp measurable_snd)).eNorm.pow_const 2).lintegral_prod_right'
  have hfin := (hr.trans_lt ENNReal.ofReal_lt_top).ne
  simp_rw [he]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hr

end OracleCount
