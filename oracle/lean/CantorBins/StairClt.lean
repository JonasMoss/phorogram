module

public import CantorBins.StairStage
import Mathlib.Tactic

/-!
# The limit law with many small flat intervals

The limit of the centred greatest count for a density with flat intervals of probabilities `p k` is
a normal variable plus `∑ √p_k (R_k - √(π/2))` with independent Rayleigh variables. If all `p k` are
small then this is close to a normal law, with `2 - π/2` for each unit of probability (`clt`). The
proof compares characteristic functions factor by factor. The second moments are equal.
-/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins

variable {K : ℕ} {ε : ℝ}

/-- The limit law in `NormalLimit` for the greatest count. -/
def mixLaw (r : ℝ≥0) (p : Fin K → ℝ) : Measure ℝ := (limitLaw r K).map fun z =>
  z.1 + ∑ k, √(p k) * (z.2 k - √(Real.pi / 2))

theorem rayleigh_second : ∫ z, z ^ 2 ∂rayleigh = 2 := by
  have h := FlatPiece.rayleigh_layer one_pos (g := fun x : ℝ => x ^ 2) (g' := fun x => 2 * x)
    (C := 2) (fun x => by simpa using hasDerivAt_pow 2 x) (by fun_prop) fun x hx => by
      rw [Real.norm_of_nonneg (by positivity)]; linarith
  simp only [Real.sqrt_one, one_mul, mul_one, smul_eq_mul, zero_pow two_ne_zero, zero_add] at h
  rw [h]
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have e : ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2)) * (2 * x) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_one, Real.rpow_two]
    rw [show -(x ^ 2 / 2) = -(1 / 2) * x ^ 2 by ring]; ring
  rw [e, h2]
  norm_num [Real.rpow_neg]

/-- The variance of the Rayleigh law. -/
def rayVar : ℝ := 2 - Real.pi / 2

theorem rayVar_pos : 0 < rayVar := by unfold rayVar; linarith [Real.pi_lt_four]

theorem rayleigh_memLp : MemLp id 2 rayleigh :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 FlatPiece.rayleigh_sq

/-- The Rayleigh variable, centred. -/
theorem rayleigh_centred : ∫ z, (z - √(Real.pi / 2)) ∂rayleigh = 0 ∧
    ∫ z, (z - √(Real.pi / 2)) ^ 2 ∂rayleigh = rayVar := by
  have i1 : Integrable (fun z : ℝ => z) rayleigh := FlatPiece.rayleigh_abs
  have hs : √(Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  constructor
  · rw [integral_sub i1 (integrable_const _), FlatPiece.rayleigh_mean]; simp
  · have e : (fun z : ℝ => (z - √(Real.pi / 2)) ^ 2) = fun z => z ^ 2 -
        (2 * √(Real.pi / 2) * z - √(Real.pi / 2) ^ 2) := by funext z; ring
    have i2 : Integrable (fun z : ℝ => 2 * √(Real.pi / 2) * z - √(Real.pi / 2) ^ 2) rayleigh :=
      (i1.const_mul _).sub (integrable_const _)
    rw [e, integral_sub FlatPiece.rayleigh_sq i2,
      integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul,
      FlatPiece.rayleigh_mean, rayleigh_second, rayVar]
    rw [integral_const, probReal_univ, one_smul]
    nlinarith

/-- One factor: the characteristic function of `√q (R - √(π/2))` near that of a normal law. -/
theorem one_factor {η : ℝ} (hη : 0 < η) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ q t : ℝ, 0 ≤ q → √q * |t| ≤ s₀ →
    ‖charFun (rayleigh.map fun z => √q * (z - √(Real.pi / 2))) t -
      ((Real.exp (-(q * rayVar * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ η * (q * t ^ 2) := by
  have hσ : 0 < √rayVar := Real.sqrt_pos.2 rayVar_pos
  have hσ2 : √rayVar ^ 2 = rayVar := Real.sq_sqrt rayVar_pos.le
  obtain ⟨c1, c2⟩ := rayleigh_centred
  let W (z : ℝ) : ℝ := (√rayVar)⁻¹ * (z - √(Real.pi / 2))
  have h1 := taylor_charFun_two (P := rayleigh) (X := W) (by unfold W; fun_prop)
    (by simp only [W]; rw [integral_const_mul, c1, mul_zero]) (by
      simp only [W, Pi.pow_apply, mul_pow]
      rw [integral_const_mul, c2, inv_pow, hσ2, inv_mul_cancel₀ rayVar_pos.ne'])
  have h2 := taylor_charFun_two (P := gaussianReal 0 1) (X := id) aemeasurable_id
    (by simp) (by simpa using (gauss_sq 1).2)
  have h3 := h1.sub h2
  obtain ⟨s₁, hs₁, h4⟩ := Metric.eventually_nhds_iff.1
    (h3.def (show (0 : ℝ) < η / rayVar from div_pos hη rayVar_pos))
  refine ⟨s₁ / (2 * √rayVar), by positivity, fun q t hq ht => ?_⟩
  have hs : dist (√q * √rayVar * t) 0 < s₁ := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ht
    nlinarith
  have h5 := h4 hs
  have e1 : charFun (rayleigh.map fun z => √q * (z - √(Real.pi / 2))) t =
      charFun (rayleigh.map W) (√q * √rayVar * t) := by
    have : (fun z : ℝ => √q * (z - √(Real.pi / 2))) = fun z => (√q * √rayVar) * W z := by
      funext z; simp only [W]; field_simp
    rw [this, charFun_map_mul_comp (by unfold W; fun_prop)]
  have e2 : charFun ((gaussianReal 0 1).map id) (√q * √rayVar * t) =
      ((Real.exp (-(q * rayVar * t ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Measure.map_id, charFun_gaussianReal]
    have : (√q * √rayVar * t) ^ 2 = q * rayVar * t ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq, hσ2]
    rw [← this]; push_cast; congr 1; ring
  rw [e2] at h5
  rw [e1]
  have e3 : ‖(√q * √rayVar * t) ^ 2‖ = q * rayVar * t ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hq, hσ2]
  have e4 : η / rayVar * ‖(√q * √rayVar * t) ^ 2‖ = η * (q * t ^ 2) := by
    rw [e3]; have := rayVar_pos.ne'; field_simp
  rw [e4] at h5
  refine le_trans (le_of_eq ?_) h5
  congr 1; ring

theorem norm_prod_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    have h1 : ‖∏ j ∈ s, a j‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ha j
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ih

instance (r : ℝ≥0) : IsProbabilityMeasure (limitLaw r K) := by unfold limitLaw; infer_instance

theorem mix_prob (r : ℝ≥0) (p : Fin K → ℝ) : IsProbabilityMeasure (mixLaw r p) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The second moment of the limit law. -/
theorem mix_sq (r : ℝ≥0) {p : Fin K → ℝ} (h0 : ∀ k, 0 ≤ p k) :
    Integrable (fun x => x ^ 2) (mixLaw r p) ∧
      ∫ x, x ^ 2 ∂mixLaw r p = r + (∑ k, p k) * rayVar := by
  obtain ⟨p1, p2, p3⟩ := ray_sum (fun k => √(p k)) (√(Real.pi / 2))
  set ν := Measure.pi fun k => rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2))
  have hs : Measurable fun z : Fin K → ℝ => ∑ k, z k := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hs.aemeasurable).2 p1
  obtain ⟨q1, q2⟩ := plus_sq p2 r
  rw [p3] at q1 q2
  refine ⟨q1, q2.trans ?_⟩
  congr 1
  obtain ⟨c1, c2⟩ := rayleigh_centred
  have hg (k) : Measurable fun z : ℝ => √(p k) * (z - √(Real.pi / 2)) := by fun_prop
  have hP (k) : IsProbabilityMeasure (rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2))) :=
    (Measure.isProbabilityMeasure_map_iff (hg k).aemeasurable).2 inferInstance
  have m2 (k) : MemLp id 2 (rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2))) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (hg k).aemeasurable]
    exact (rayleigh_memLp.sub (memLp_const _)).const_mul _
  have m0 (k) : ∫ x, x ∂(rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2))) = 0 := by
    rw [integral_map (hg k).aemeasurable (by fun_prop), integral_const_mul, c1, mul_zero]
  have mv (k) : Var[id; rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2))] = p k * rayVar := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id, m0, sub_zero]
    rw [integral_map (hg k).aemeasurable (by fun_prop)]
    simp only [mul_pow]
    rw [integral_const_mul, c2, Real.sq_sqrt (h0 k)]
  have hv := variance_sum_pi (μ := fun k => rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2)))
    (X := fun _ => id) m2
  simp only [mv, id] at hv
  rw [← Finset.sum_mul] at hv
  have m4 (k) : ∫ z : Fin K → ℝ, z k ∂ν = 0 := by
    have h := (measurePreserving_eval (fun k => rayleigh.map fun z =>
      √(p k) * (z - √(Real.pi / 2))) k).map_eq
    rw [← m0 k, ← h, integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
  have i4 (k) : Integrable (fun z : Fin K → ℝ => z k) ν :=
    ((m2 k).comp_measurePreserving (measurePreserving_eval _ k)).integrable one_le_two
  rw [← hv, integral_map hs.aemeasurable (by fun_prop), variance_eq_integral
    (Finset.aemeasurable_sum _ fun k _ => (measurable_pi_apply k).aemeasurable)]
  have e : ∫ z : Fin K → ℝ, (∑ k, fun z : Fin K → ℝ => z k) z ∂ν = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => i4 k]; simp [m4]
  change _ = ∫ z, ((∑ k, fun z : Fin K → ℝ => z k) z - _) ^ 2 ∂ν
  rw [e]; simp only [Finset.sum_apply, sub_zero]

/-- **Many small Rayleigh terms are close to a normal law.** -/
theorem clt (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (K : ℕ) (r : ℝ≥0) (p : Fin K → ℝ),
    (∀ k, 0 ≤ p k) → (∀ k, p k ≤ ρ) → ∑ k, p k ≤ 1 →
      Stage ε (mixLaw r p) (gaussianReal 0 (r + ((∑ k, p k) * rayVar).toNNReal)) := by
  obtain ⟨s₀, h0, h1⟩ := one_factor (η := ε ^ 3) (by positivity)
  refine ⟨(s₀ * ε) ^ 2, by positivity, fun K r p hp hρ hs => ⟨fun t ht => ?_, ?_⟩⟩
  · obtain ⟨p1, p2, p3⟩ := ray_sum (fun k => √(p k)) (√(Real.pi / 2))
    set ν := Measure.pi fun k => rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2))
    have hS : Measurable fun z : Fin K → ℝ => ∑ k, z k := by fun_prop
    have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hS.aemeasurable).2 p1
    have hP (k) : IsProbabilityMeasure (rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2))) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have hsum : 0 ≤ (∑ k, p k) * rayVar :=
      mul_nonneg (Finset.sum_nonneg fun k _ => hp k) rayVar_pos.le
    have e1 : charFun (mixLaw r p) t = Complex.exp (-(r * t ^ 2 / 2) : ℝ) *
        ∏ k, charFun (rayleigh.map fun z => √(p k) * (z - √(Real.pi / 2))) t := by
      rw [mixLaw, ← p3, plus_char, charFun_map_sum_pi_eq_prod, Finset.prod_apply]
    have e2 : charFun (gaussianReal 0 (r + ((∑ k, p k) * rayVar).toNNReal)) t =
        Complex.exp (-(r * t ^ 2 / 2) : ℝ) *
          ∏ k, ((Real.exp (-(p k * rayVar * t ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [charFun_gaussianReal, ← Complex.ofReal_prod, ← Real.exp_sum, Complex.ofReal_exp,
        ← Complex.exp_add, ← Complex.ofReal_add]
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [show ((r + ((∑ k, p k) * rayVar).toNNReal : ℝ≥0) : ℂ) =
        (((r : ℝ) + (∑ k, p k) * rayVar : ℝ) : ℂ) by
          rw [← Real.coe_toNNReal _ hsum]; push_cast; simp]
      push_cast; congr 1; ring
    rw [e1, e2, ← mul_sub, norm_mul]
    have n1 : ‖Complex.exp (-(r * t ^ 2 / 2) : ℝ)‖ ≤ 1 := by
      rw [Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    refine (mul_le_of_le_one_left (norm_nonneg _) n1).trans
      ((norm_prod_sub_le _ _ _ (fun k => norm_charFun_le_one _) fun k => ?_).trans ?_)
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by
        have := hp k; have := rayVar_pos; positivity))
    · have ht2 : ε ^ 2 * t ^ 2 ≤ 1 := by
        rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos hε]
        rw [le_div_iff₀ hε, mul_comm] at ht
        exact pow_le_one₀ (by positivity) ht
      calc _ ≤ ∑ k, ε ^ 3 * (p k * t ^ 2) := Finset.sum_le_sum fun k _ => h1 _ _ (hp k) (by
            have a1 : √(p k) ≤ s₀ * ε := Real.sqrt_le_iff.2 ⟨by positivity, hρ k⟩
            calc √(p k) * |t| ≤ s₀ * ε * (1 / ε) := by gcongr
              _ = s₀ := by field_simp)
        _ = ε * (ε ^ 2 * t ^ 2) * ∑ k, p k := by rw [Finset.mul_sum]; congr 1; ext k; ring
        _ ≤ ε * 1 * 1 := by
            have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hp k
            gcongr
        _ = ε := by ring
  · rw [(mix_sq r hp).2, (gauss_sq _).2, NNReal.coe_add, Real.coe_toNNReal _
      (mul_nonneg (Finset.sum_nonneg fun k _ => hp k) rayVar_pos.le), sub_self, abs_zero]
    exact hε.le

end CantorBins.Stair
