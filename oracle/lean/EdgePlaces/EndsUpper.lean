module

public import EdgePlaces.EndsLower
import Mathlib.Tactic

/-! # Long budgets for a general curve: upper bound

`ends_upper`: some density ρ has ∫ θ f ψ(ν ρ/θ) - C ∫ θ f at most about c ν^(-p) I_p^(1+p). For p ≥ 2
it is ρ_p of `best_edges`. For p < 2 it is ρ_p mixed with a small share δ of the uniform density,
δ = ν^(-(2-p)/4). Then places with few edges cost at most a multiple of (δ ν)^(-2) ∫ f'². -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot GridGeneral ScoreWeight
variable {f ρ : ℝ → ℝ} {ψ : ℝ → ℝ≥0∞} {a b c C p q r ν κ y : ℝ}

/-- ψ is below C + κ r^(-p), except for small r. -/
theorem EndLaw.up (E : EndLaw ψ C c p) (h : c < κ) : ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∀ r, 0 < r →
    ψ r ≤ ENNReal.ofReal (C + κ * r^(-p) + if r < R then B * r^(-(max p 2)) else 0) := by
  obtain ⟨R₀, h1⟩ := eventually_atTop.1 (E.lim.eventually_lt_const h)
  obtain ⟨A, h2⟩ := E.below
  have hκ : 0 < κ := E.pos.trans h
  set R := max R₀ 1
  have hR : 0 < R := one_pos.trans_le (le_max_right _ _)
  set q := max p 2
  refine ⟨R, |A| * (R^(q-p) + R^(q-2)), hR, by positivity, fun r hr => ?_⟩
  split_ifs with h3
  · refine (h2 r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 (u : ℝ) (hu : u ≤ q) : r^(-u) ≤ R^(q-u) * r^(-q) := by
      rw [show -u = (q-u) + -q by ring, Real.rpow_add hr]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le h3.le (sub_nonneg.2 hu))
        (Real.rpow_nonneg hr.le _)
    have h5 : A * (r^(-p) + r^(-2:ℝ)) ≤ |A| * ((R^(q-p) + R^(q-2)) * r^(-q)) := by
      refine mul_le_mul (le_abs_self A) ?_ (by positivity) (abs_nonneg A)
      rw [add_mul]
      exact add_le_add (h4 p (le_max_left _ _)) (h4 2 (le_max_right _ _))
    have h6 : 0 ≤ κ * r^(-p) := by positivity
    linarith
  · rw [← ENNReal.ofReal_toReal (E.ne_top hr)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := h1 r ((le_max_left _ _).trans (not_lt.1 h3))
    have h5 := mul_le_mul_of_nonneg_right h4.le (Real.rpow_nonneg hr.le (-p))
    rw [mul_right_comm, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul] at h5
    linarith

/-- The power part, if there are at least q b^(1/(1+p)) edges per natural length. -/
theorem power_le (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q) (h : q * b^(1/(1+p)) ≤ r) :
    a*b*r^(-p) ≤ q^(-p) * (a*b^(1/(1+p))) := by
  have h1 : r^(-p) ≤ (q * b^(1/(1+p)))^(-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
  have h2 : b * (b^(1/(1+p)))^(-p) = b^(1/(1+p)) := by
    rw [← Real.rpow_mul hb.le]
    nth_rw 1 [← Real.rpow_one b]
    rw [← Real.rpow_add hb]
    congr 1; field_simp; ring
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hq.le (by positivity)]
  linear_combination a * q^(-p) * h2

theorem theta_cube {x : ℝ} (hx : 0 < f x) : theta f x ^ 3 * f x = |deriv f x|^2 := by
  rw [theta, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num; field_simp

/-- An integrable bound at each point. -/
theorem curveLoss_le {r G : ℝ → ℝ} (hG : Integrable G unitVol) (h0 : ∀ᵐ x ∂unitVol, 0 ≤ G x)
    (h : ∀ᵐ x ∂unitVol, ENNReal.ofReal (theta f x * f x) * ψ (r x) ≤ ENNReal.ofReal (G x)) :
    curveLoss f ψ r ≤ ENNReal.ofReal (∫ x, G x ∂unitVol) :=
  (lintegral_mono_ae h).trans_eq (ofReal_integral_eq_lintegral_ofReal hG h0).symm

theorem edgeW_int (h : H1Density f) (hI : edgeInt f p ≠ ⊤) : Integrable (edgeW f p) unitVol :=
  ⟨(edgeW_meas h p).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (edgeW_nonneg h p)]; exact hI.lt_top⟩

theorem edgeW_integral (h : H1Density f) (p : ℝ) :
    ∫ x, edgeW f p x ∂unitVol = (edgeInt f p).toReal :=
  integral_eq_lintegral_of_nonneg_ae (edgeW_nonneg h p) (edgeW_meas h p).aestronglyMeasurable

/-- The density ρ_p of `best_edges`. -/
theorem edge_alloc (h : H1Density f) (hI : edgeInt f p ≠ ⊤) (h0 : 0 < (edgeInt f p).toReal) :
    Alloc fun x => edgeW f p x / (edgeInt f p).toReal :=
  ⟨(edgeW_int h hI).div_const _, (edgeW_nonneg h p).mono fun _ hx => div_nonneg hx h0.le, by
    rw [integral_div, edgeW_integral h, div_self h0.ne']⟩

/-- The mixture for p < 2, at a fixed share δ. -/
theorem mix_le (h : H1Density f) (hC : 0 ≤ C) (hp : 0 < p) (hκ : 0 ≤ κ) {R B δ : ℝ} (hB : 0 ≤ B)
    (hψ : ∀ r, 0 < r →
      ψ r ≤ ENNReal.ofReal (C + κ * r^(-p) + if r < R then B * r^(-2:ℝ) else 0))
    (hI : edgeInt f p ≠ ⊤) (h0 : 0 < (edgeInt f p).toReal) (hν : 0 < ν) (hδ : 0 < δ) (hδ1 : δ < 1) :
    curveLoss f ψ (fun x => ν * ((1-δ) * (edgeW f p x / (edgeInt f p).toReal) + δ) / theta f x) ≤
      ENNReal.ofReal (C * ∫ x, theta f x * f x ∂unitVol +
        κ * ((1-δ) * (ν/(edgeInt f p).toReal))^(-p) * (edgeInt f p).toReal +
        B * (ν*δ)^(-2:ℝ) * ∫ x, |deriv f x|^2 ∂unitVol) := by
  set I := (edgeInt f p).toReal
  set q := (1-δ) * (ν/I)
  have hδ' : 0 < 1-δ := sub_pos.2 hδ1
  have hq : 0 < q := by positivity
  have hi1 := (free_int h).const_mul C
  have hi2 := (edgeW_int h hI).const_mul (κ * q^(-p))
  have hi3 := (sq_int h).const_mul (B * (ν*δ)^(-2:ℝ))
  have hi12 : Integrable (fun x => C * (theta f x * f x) + κ * q^(-p) * edgeW f p x) unitVol :=
    hi1.add hi2
  have e : C * ∫ x, theta f x * f x ∂unitVol + κ * q^(-p) * I +
      B * (ν*δ)^(-2:ℝ) * ∫ x, |deriv f x|^2 ∂unitVol = ∫ x, (C * (theta f x * f x) +
        κ * q^(-p) * edgeW f p x + B * (ν*δ)^(-2:ℝ) * |deriv f x|^2) ∂unitVol := by
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul, edgeW_integral h]
  rw [e]
  refine curveLoss_le (hi12.add hi3) ?_ ?_
  · filter_upwards [free_nonneg h, edgeW_nonneg h p] with x h1 h2
    positivity
  filter_upwards [free_nonneg h, edgeW_nonneg h p, edgeW_eq h p, theta_nonneg h, h1_ae h]
    with x h1 h2 h3 h4 h5
  rcases h4.eq_or_lt with h6 | h6
  · simp [← h6]
  have hf : 0 < f x := h5.1.lt_of_ne' fun h7 => h6.ne' (theta_zero h7)
  set r := ν * ((1-δ) * (edgeW f p x / I) + δ) / theta f x
  have hr1 : ν*δ / theta f x ≤ r := by
    unfold r
    gcongr
    have : 0 ≤ (1-δ) * (edgeW f p x / I) := by positivity
    linarith
  have hr2 : q * (f x)^(1/(1+p)) ≤ r := by
    have : q * (f x)^(1/(1+p)) = ν * ((1-δ) * (edgeW f p x / I)) / theta f x := by
      rw [h3]; unfold q; field_simp
    rw [this]; unfold r
    gcongr; linarith
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hr1
  refine (mul_le_mul_right (hψ r hr) _).trans ?_
  rw [← ENNReal.ofReal_mul h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 := mul_le_mul_of_nonneg_left (power_le hp h4 hf hq hr2) hκ
  rw [← h3] at h7
  have h8 : theta f x * f x * r^(-2:ℝ) ≤ (ν*δ)^(-2:ℝ) * |deriv f x|^2 := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hr1
      (by norm_num : (-2:ℝ) ≤ 0)) h1).trans_eq ?_
    rw [← theta_cube hf, Real.div_rpow (by positivity) h4, Real.rpow_neg h4, div_inv_eq_mul]
    norm_num; ring
  have h9 : theta f x * f x * (if r < R then B * r^(-2:ℝ) else 0) ≤
      B * (ν*δ)^(-2:ℝ) * |deriv f x|^2 := by
    split_ifs
    · linarith [mul_le_mul_of_nonneg_left h8 hB]
    · rw [mul_zero]; positivity
  linarith

/-- The density ρ_p itself for p ≥ 2. -/
theorem pure_le (h : H1Density f) (hC : 0 ≤ C) (hp : 0 < p) (hκ : 0 ≤ κ) {R B : ℝ} (hB : 0 ≤ B)
    (hψ : ∀ r, 0 < r → ψ r ≤ ENNReal.ofReal (C + κ * r^(-p) + if r < R then B * r^(-p) else 0))
    (hI : edgeInt f p ≠ ⊤) (h0 : 0 < (edgeInt f p).toReal) (hν : 0 < ν) :
    curveLoss f ψ (fun x => ν * (edgeW f p x / (edgeInt f p).toReal) / theta f x) ≤
      ENNReal.ofReal (C * ∫ x, theta f x * f x ∂unitVol + (ν/(edgeInt f p).toReal)^(-p) *
        (κ * (edgeInt f p).toReal + B * ∫ x,
          ({x | ν/(edgeInt f p).toReal * (f x)^(1/(1+p)) < R}).indicator (edgeW f p) x ∂unitVol)) := by
  set I := (edgeInt f p).toReal
  set q := ν/I
  have hq : 0 < q := by positivity
  have hS : NullMeasurableSet {x | q * (f x)^(1/(1+p)) < R} unitVol :=
    nullMeasurableSet_lt (((h1_aemeas h).snd.pow_const _).const_mul q) aemeasurable_const
  have hi0 := (edgeW_int h hI).indicator₀ hS
  have hi1 := (free_int h).const_mul C
  have hi2 := (edgeW_int h hI).const_mul (q^(-p) * κ)
  have hi3 := hi0.const_mul (q^(-p) * B)
  have hi12 : Integrable (fun x => C * (theta f x * f x) + q^(-p) * κ * edgeW f p x) unitVol :=
    hi1.add hi2
  have e : C * ∫ x, theta f x * f x ∂unitVol + q^(-p) * (κ * I + B * ∫ x,
      ({x | q * (f x)^(1/(1+p)) < R}).indicator (edgeW f p) x ∂unitVol) =
      ∫ x, (C * (theta f x * f x) + q^(-p) * κ * edgeW f p x + q^(-p) * B *
        ({x | q * (f x)^(1/(1+p)) < R}).indicator (edgeW f p) x) ∂unitVol := by
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul, edgeW_integral h]
    ring
  rw [e]
  refine curveLoss_le (hi12.add hi3) ?_ ?_
  · filter_upwards [free_nonneg h, edgeW_nonneg h p] with x h1 h2
    have : 0 ≤ ({x | q * (f x)^(1/(1+p)) < R}).indicator (edgeW f p) x := by
      by_cases h3 : x ∈ {x | q * (f x)^(1/(1+p)) < R}
      · rwa [indicator_of_mem h3]
      · rw [indicator_of_notMem h3]
    positivity
  filter_upwards [free_nonneg h, edgeW_eq h p, theta_nonneg h, h1_ae h] with x h1 h3 h4 h5
  rcases h4.eq_or_lt with h6 | h6
  · have : edgeW f p x = 0 := by rw [h3, ← h6, zero_mul]
    simp [← h6, indicator, this]
  have hf : 0 < f x := h5.1.lt_of_ne' fun h7 => h6.ne' (theta_zero h7)
  have hr : ν * (edgeW f p x / I) / theta f x = q * (f x)^(1/(1+p)) := by
    rw [h3]; unfold q; field_simp
  rw [hr]
  refine (mul_le_mul_right (hψ _ (by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 := power_le hp h4 hf hq le_rfl
  rw [← h3] at h7
  have h8 := mul_le_mul_of_nonneg_left h7 hκ
  have h9 := mul_le_mul_of_nonneg_left h7 hB
  simp only [indicator, mem_ofPred_eq]
  split_ifs
  · linarith
  · linarith

end OracleCount.EdgePlaces
