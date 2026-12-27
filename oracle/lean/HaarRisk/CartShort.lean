module
public import HaarRisk.CartSpine
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Deterministic contributions at two short length cutoffs.
The Brownian tube estimate and grid covering are on paper in cart-short.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Short

open MeasureTheory Long

def payment : ℝ := 9/1024

/-- The bias gain cannot be responsible for a payment below threshold. -/
theorem small_noise {l L p z : ℝ} (hl : 0.2275 ≤ l) (hL : 3.63 ≤ L)
    (hp : p ∈ Set.Icc (1/4 : ℝ) (3/4))
    (h : L / l * min (z^2) (l^3*p*(1-p)/4) < payment) :
    |z| < 0.05 * Real.sqrt l := by
  have hpos : 0 < l := by linarith
  have hL' : 0 < L := by linarith
  have hg : 3/16 ≤ p*(1-p) := by nlinarith [hp.1,hp.2]
  have h₁ : payment ≤ L * (l^2 * (p*(1-p)) / 4) := by
    have h₂ := mul_le_mul (pow_le_pow_left₀ (by norm_num) hl 2) hg
      (by norm_num) (sq_nonneg l)
    have h₃ := mul_le_mul hL h₂ (by norm_num) hL'.le
    unfold payment
    linarith
  have h₂ : payment ≤ L / l * (l^3*p*(1-p)/4) := by
    convert h₁ using 1
    field_simp
  rw [mul_min_of_nonneg _ _ (div_nonneg hL'.le hpos.le)] at h
  have hz := (min_lt_iff.mp h).resolve_right (not_lt.mpr h₂)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos] at hz
  unfold payment at hz
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hpos.le]
  linarith [mul_le_mul_of_nonneg_right hL (sq_nonneg z)]

/-- The largest normalized tube occurs at the upper length cutoff.
h is the length of the fixed subwindow and b includes the drift allowance. -/
theorem tube {l h b : ℝ} (hl : 0.2275 ≤ l) (hu : l ≤ 0.91)
    (hh : l/2 - 0.02 ≤ h) (hh' : h ≤ l/2)
    (hb : b ≤ l^2/8 + 0.025*l + h^2/16) :
    b ≤ 0.213 * Real.sqrt h := by
  have hpos : 0 < h := by linarith
  have h₁ : b ≤ 0.153*l := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ l by linarith),
      pow_le_pow_left₀ hpos.le hh' 2]
  have h₂ : 0.435*l^2 ≤ 0.91^2*h := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 0.435*l - 0.0182 by linarith)]
  apply h₁.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
  linarith

/-- Arithmetic for the 24 by 24 affine grid and the Brownian
survival estimate with two final time steps of length 1/50. -/
theorem constants :
    (0.213 : ℝ) * (1 + 1/24) < 0.222 ∧
    25 < Real.pi^2 / (8*0.222^2) ∧
    35 * 91 * 24^2 * (8 * 1.6 * Real.exp (2*0.213^2) * Real.exp (-24)) <
      (0.001 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (Real.pi - 3.14), Real.pi_gt_d2]
  have h₁ : Real.exp (2*0.213^2) ≤ 1/0.909 := by
    have h := Real.add_one_le_exp (-(2*0.213^2))
    rw [Real.exp_neg, inv_eq_one_div] at h
    rw [le_div_iff₀ (by norm_num)]
    linarith [(le_div_iff₀ (Real.exp_pos _)).mp h, Real.exp_pos (2*0.213^2)]
  have h₂ : Real.exp (-24) ≤ 1/(2.718:ℝ)^24 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show 2.718 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 24 |>.trans
      (Real.exp_natCast_mul 24 1).symm.le
  linarith [mul_le_mul h₁ h₂ (Real.exp_pos _).le (by norm_num)]

/-- No search is needed below the cutoff, including at the next child. -/
theorem cutoff {l : ℕ → ℝ} (h0 : l 0 ≤ 2097152)
    (hs : ∀ i, l (i+1) ≤ 3/4 * l i) : l 51 ≤ 0.91 ∧ l 52 ≤ 0.67 := by
  have hl (i : ℕ) : l i ≤ (3/4)^i * 2097152 := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ]; linarith [hs i]
  exact ⟨(hl 51).trans (by norm_num), (hl 52).trans (by norm_num)⟩

/-- The absolute winning contrast bounds the whole middle window.
h and h' are the standard deviations at the winner and another site. -/
theorem residual {l z h h' y : ℝ} (hl : 0 < l)
    (hz : |z| ≤ 0.05 * Real.sqrt l)
    (hh : h ∈ Set.Icc 0 (Real.sqrt l / 2))
    (hh' : h' ∈ Set.Icc 0 (Real.sqrt l / 2))
    (hwin : |y| ≤ h' * |l*h/2+z|) :
    |y| ≤ l^2/8 + 0.025*l := by
  have ha := (abs_add_le (l*h/2) z).trans (add_le_add le_rfl hz)
  rw [abs_of_nonneg (by have := hh.1; positivity : 0 ≤ l*h/2)] at ha
  have hb : |l*h/2+z| ≤ l*(Real.sqrt l/2)/2 + 0.05*Real.sqrt l := by
    linarith [mul_le_mul_of_nonneg_left hh.2 hl.le]
  apply (hwin.trans (mul_le_mul hh'.2 hb (abs_nonneg _) (by positivity))).trans
  nlinarith [Real.sq_sqrt hl.le, congrArg (fun u => l*u) (Real.sq_sqrt hl.le)]

/-- Disjoint bad frontier intervals inject into grid windows. The
expected count bound suffices regardless of dependence between windows. -/
theorem count {R prob sites expected : ℝ} (hr : 0 < R)
    (hs : sites ≤ 100*R)
    (he : expected ≤ sites * (35 * 24^2 *
        (8 * 1.6 * Real.exp (2*0.213^2) * Real.exp (-24))))
    (hp : prob ≤ 0.91 * expected / R) : prob ≤ 0.001 := by
  apply hp.trans
  rw [div_le_iff₀ hr]
  have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ 35 * 24^2 *
    (8 * 1.6 * Real.exp (2*0.213^2) * Real.exp (-24)) by positivity)
  linarith [mul_le_mul_of_nonneg_right constants.2.2.le hr.le]


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Credit the last split even with an arbitrary dependence between
the exceptional event and the score on the remainder of the branch. -/
theorem last_credit {X Z : Ω → ℝ} {bad : Set Ω} (hm : MeasurableSet bad)
    (hx : Integrable X μ) (hz : Integrable Z μ)
    (hp : μ.real bad ≤ 0.001)
    (h0 : ∀ ω, 0 ≤ X ω) (h8 : ∀ ω, X ω ≤ 8)
    (hle : ∀ ω, X ω ≤ Z ω)
    (hgood : ∀ ω ∉ bad, min 8 (X ω + payment) ≤ Z ω) :
    (1-payment/8) * (∫ ω, X ω ∂μ) + 0.999 * payment ≤ ∫ ω, Z ω ∂μ := by
  have hi : Integrable (bad.indicator (fun _ : Ω => payment)) μ :=
    (integrable_const _).indicator hm
  have h := integral_mono ((hx.const_mul (1-payment/8)).add (integrable_const payment))
    (hz.add hi) (by
      intro ω
      simp only [Pi.add_apply]
      by_cases hw : ω ∈ bad
      · rw [Set.indicator_of_mem hw]
        unfold payment
        linarith [hle ω, h0 ω]
      rw [Set.indicator_of_notMem hw]
      have ha := hgood ω hw
      unfold payment at *
      rcases le_total 8 (X ω + 9/1024) with he|he
      · rw [min_eq_left he] at ha
        linarith [h8 ω]
      · rw [min_eq_right he] at ha
        linarith [h0 ω])
  simp only [Pi.add_apply] at h
  rw [integral_add (hx.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      integral_add hz hi, integral_indicator_const _ hm, smul_eq_mul,
      probReal_univ, smul_eq_mul] at h
  unfold payment at *
  linarith

theorem gap {B C : ℕ → Phase → ℝ} {X : Phase → ℝ}
    (hstart : ∀ s, 3.0346 ≤ X s)
    (hadd : ∀ s, (1-payment/8)*X s + 0.999*payment ≤ B 0 s)
    (hdrop : ∀ k s, ∃ d : Audit.Scale k, B k s - B (k+1) s ≤ d.loss)
    (hcost : ∀ k s, B k s ≤ C k s) :
    ∀ k s, 3.000117 ≤ C k s := by
  apply Spine.gap _ hdrop hcost
  intro s
  have h := hadd s
  unfold payment at h
  linarith [hstart s]

/-- At the smaller cutoff, failure of the length-dependent payment
requires a noise smaller than the signal at the winning cut. -/
theorem missed {l L p z : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hp : p ∈ Set.Icc (1/4 : ℝ) (3/4))
    (h : L / l * min (z^2) (l^3*p*(1-p)/4) < 3*L*l^2/64) :
    z^2 < l^3*p*(1-p)/4 := by
  by_contra! hle
  rw [min_eq_right hle, div_mul_eq_mul_div, div_lt_iff₀ hl] at h
  have hg : 3/16 ≤ p*(1-p) := by nlinarith [hp.1,hp.2]
  linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ L*l^3 by positivity)]

theorem narrow {l h b : ℝ} (hl : 0.22 ≤ l) (hu : l ≤ 0.67)
    (hh : l/2 - 0.02 ≤ h) (hh' : h ≤ l/2)
    (hb : b ≤ l^2/4 + h^2/16) :
    b ≤ 0.213 * Real.sqrt h := by
  have hpos : 0 < h := by linarith
  have h₁ : b ≤ 0.178*l := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ l by linarith),
      pow_le_pow_left₀ hpos.le hh' 2]
  have h₂ : 0.315*l^2 ≤ 0.67^2*h := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 0.315*l - 0.0134 by linarith)]
  apply h₁.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
  linarith

/-- Even on a bad path the added price cannot exceed 0.077. -/
theorem price_cap {l L : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 0.67) (hL : L ≤ 3.64) :
    3*L*l^2/64 ≤ 0.077 := by
  linarith [mul_le_mul_of_nonneg_right hL (sq_nonneg l),
    pow_le_pow_left₀ hl.1 hl.2 2]

theorem priced_mean {Y Z : Ω → ℝ} {bad : Set Ω} (hm : MeasurableSet bad)
    (hy : Integrable Y μ) (hz : Integrable Z μ)
    (hp : μ.real bad ≤ 0.001) (hle : ∀ ω ∉ bad, Y ω ≤ Z ω)
    (hcap : ∀ ω, Y ω ≤ Z ω + 0.077) :
    (∫ ω, Y ω ∂μ) - 0.000077 ≤ ∫ ω, Z ω ∂μ := by
  have hi : Integrable (bad.indicator (fun _ : Ω => (0.077:ℝ))) μ :=
    (integrable_const _).indicator hm
  have h := integral_mono hy (hz.add hi) (by
    intro ω
    by_cases hw : ω ∈ bad
    · simpa [hw] using hcap ω
    simpa [hw] using hle ω hw)
  simp only [Pi.add_apply] at h
  rw [integral_add hz hi, integral_indicator_const _ hm, smul_eq_mul] at h
  linarith

end OracleCount.Cart.Short
