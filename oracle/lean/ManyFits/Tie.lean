module
public import H1Counts.Density
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Two disjoint sets rarely hold the same number of observations. The proof writes the event as an
integral of the characteristic function of the difference. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : Set ℝ} {n : ℕ}

/-- One on A and minus one on B. -/
def sign (A B : Set ℝ) (x : ℝ) : ℤ := A.indicator 1 x - B.indicator 1 x

theorem sign_measurable (hA : MeasurableSet A) (hB : MeasurableSet B) : Measurable (sign A B) :=
  (measurable_one.indicator hA).sub (measurable_one.indicator hB)

private theorem circle (k : ℤ) : (∫ t in (-Real.pi)..Real.pi, Complex.exp ((k*t : ℝ)*Complex.I)) =
    if k = 0 then 2*Real.pi else 0 := by
  split
  · next h => simp [h]; ring
  · next h =>
    have hk : (k:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e (t : ℝ) : Complex.exp ((k*t : ℝ)*Complex.I) = Complex.exp ((k:ℂ)*Complex.I*t) := by
      congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hk,Complex.ofReal_zero,div_eq_zero_iff]
    left
    rw [sub_eq_zero,Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k,by push_cast; ring⟩

private theorem char_bound (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (hp : μ.real A+μ.real B ≤ 1/2) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖∫ x, Complex.exp ((sign A B x*t : ℝ)*Complex.I) ∂μ‖^2 ≤
      Real.exp (-(μ.real A+μ.real B)*(2/Real.pi^2*t^2)) := by
  set a := μ.real A
  set b := μ.real B
  have ha : 0 ≤ a := measureReal_nonneg
  have hb : 0 ≤ b := measureReal_nonneg
  have ip (x : ℝ) : Complex.exp ((sign A B x*t : ℝ)*Complex.I) =
      1+A.indicator (fun _ => Complex.exp (t*Complex.I)-1) x+
        B.indicator (fun _ => Complex.exp (-t*Complex.I)-1) x := by
    by_cases h1 : x ∈ A
    · have h2 : x ∉ B := disjoint_left.mp hd h1
      simp [sign,h1,h2]
    · by_cases h2 : x ∈ B <;> simp [sign,h1,h2]
  have iA : Integrable (A.indicator fun _ => Complex.exp (t*Complex.I)-1) μ :=
    (integrable_const _).indicator hA
  have iB : Integrable (B.indicator fun _ => Complex.exp (-t*Complex.I)-1) μ :=
    (integrable_const _).indicator hB
  simp_rw [ip]
  have i1 : Integrable (fun x => 1+A.indicator (fun _ => Complex.exp (t*Complex.I)-1) x) μ :=
    (integrable_const _).add iA
  rw [integral_add i1 iB,integral_add (integrable_const _) iA,
    integral_indicator_const _ hA,integral_indicator_const _ hB,integral_const,probReal_univ,
    one_smul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change _ ≤ Real.exp (-(a+b)*_)
  have e1 : Complex.exp (t*Complex.I) = Real.cos t+Real.sin t*Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; rfl
  have e2 : Complex.exp (-t*Complex.I) = Real.cos t-Real.sin t*Complex.I := by
    rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]; push_cast; ring
  rw [e1,e2]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im]
  change (1+(a*_-0*_)+(b*_-0*_))*(1+(a*_-0*_)+(b*_-0*_))+
    (0+(a*_+0*_)+(b*_+0*_))*(0+(a*_+0*_)+(b*_+0*_)) ≤ _
  have h1 := Real.cos_sq_add_sin_sq t
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_cos t
  have h4 := Real.cos_le_one_sub_mul_cos_sq ht
  refine le_trans ?_ ((Real.add_one_le_exp (-(a+b)*(1-Real.cos t))).trans (Real.exp_le_exp.mpr ?_))
  · set c := Real.cos t
    set s := Real.sin t
    have h5 : s^2 = 1-c^2 := by linarith
    have h6 : (a-b)^2*s^2 ≤ (a+b)^2*s^2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [mul_nonneg ha hb]
    have h7 : (a+b)^2*(1-c) ≤ (a+b)*(1/2)*(1-c) := by
      have := sub_nonneg.mpr h2
      rw [pow_two]; gcongr
    rw [h5] at h6
    nlinarith
  · have h5 := mul_le_mul_of_nonneg_left (show 2/Real.pi^2*t^2 ≤ 1-Real.cos t by linarith)
      (add_nonneg ha hb)
    linarith

/-- The two counts agree with probability at most (n p)^(-1/2), where p is the joint mass. -/
theorem tie_prob (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (hp : μ.real A+μ.real B ≤ 1/2) (h0 : 0 < n*(μ.real A+μ.real B)) :
    (iidLaw μ n).real {X | ∑ i, sign A B (X i) = 0} ≤ 1/√(n*(μ.real A+μ.real B)) := by
  set p := μ.real A+μ.real B
  have hs := sign_measurable hA hB
  have hpi := Real.pi_pos
  let F (X : Fin n → ℝ) (t : ℝ) := Complex.exp (((∑ i, sign A B (X i) : ℤ)*t : ℝ)*Complex.I)
  have hD : Measurable fun X : Fin n → ℝ => ((∑ i, sign A B (X i) : ℤ) : ℝ) :=
    (measurable_from_top (f := fun k : ℤ => (k:ℝ))).comp
      (Finset.measurable_sum _ fun i _ => hs.comp (measurable_pi_apply i))
  have hF : Measurable (Function.uncurry F) := by
    refine Complex.measurable_exp.comp (Measurable.mul_const ?_ _)
    exact Complex.measurable_ofReal.comp ((hD.comp measurable_fst).mul measurable_snd)
  have hnF (X t) : ‖F X t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have : IsProbabilityMeasure (iidLaw μ n) := by unfold iidLaw; infer_instance
  have hS : MeasurableSet {X : Fin n → ℝ | ∑ i, sign A B (X i) = 0} := by
    have := measurableSet_eq_fun hD (measurable_const (a := (0:ℝ)))
    simpa only [Int.cast_eq_zero] using this
  have h1 : ((iidLaw μ n).real {X | ∑ i, sign A B (X i) = 0} : ℂ)*(2*Real.pi) =
      ∫ t in (-Real.pi)..Real.pi, ∫ X, F X t ∂iidLaw μ n := by
    have : IsFiniteMeasure (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
      isFiniteMeasure_restrict.mpr (by simp [uIoc])
    have hsw := intervalIntegral_integral_swap (μ := iidLaw μ n) (a := -Real.pi) (b := Real.pi)
      (f := fun t X => F X t) (by
        refine Integrable.mono' (integrable_const (1:ℝ)) ?_ (ae_of_all _ fun z => (hnF z.2 z.1).le)
        exact (hF.comp measurable_swap).aestronglyMeasurable)
    rw [hsw]
    have e (X : Fin n → ℝ) : (∫ t in (-Real.pi)..Real.pi, F X t) =
        {X : Fin n → ℝ | ∑ i, sign A B (X i) = 0}.indicator (fun _ => (2*Real.pi : ℂ)) X := by
      rw [show (∫ t in (-Real.pi)..Real.pi, F X t) = _ from circle _]
      by_cases h : ∑ i, sign A B (X i) = 0 <;> simp [indicator_apply,h]
    simp_rw [e]
    rw [integral_indicator_const _ hS,Complex.real_smul]
  have h2 (t : ℝ) : (∫ X, F X t ∂iidLaw μ n) =
      (∫ x, Complex.exp ((sign A B x*t : ℝ)*Complex.I) ∂μ)^n := by
    have e (X : Fin n → ℝ) : F X t = ∏ i, Complex.exp ((sign A B (X i)*t : ℝ)*Complex.I) := by
      rw [← Complex.exp_sum]
      simp only [F]
      congr 1
      push_cast
      rw [Finset.sum_mul,Finset.sum_mul]
    simp_rw [e]
    unfold iidLaw
    rw [integral_fintype_prod_eq_pow (fun x => Complex.exp ((sign A B x*t : ℝ)*Complex.I)),
      Fintype.card_fin]
  let β := n*p/Real.pi^2
  have hβ : 0 < β := by unfold β; positivity
  have h3 (t : ℝ) (ht : |t| ≤ Real.pi) : ‖∫ X, F X t ∂iidLaw μ n‖ ≤ Real.exp (-β*t^2) := by
    rw [h2,norm_pow]
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le ?_
    rw [← pow_mul,mul_comm n 2,pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (char_bound hA hB hd hp ht) n).trans_eq ?_
    rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    congr 1; unfold β; push_cast; ring
  have h4 : (iidLaw μ n).real {X | ∑ i, sign A B (X i) = 0}*(2*Real.pi) ≤ √(Real.pi/β) := by
    have e : ‖((iidLaw μ n).real {X | ∑ i, sign A B (X i) = 0} : ℂ)*(2*Real.pi)‖ =
        (iidLaw μ n).real {X | ∑ i, sign A B (X i) = 0}*(2*Real.pi) := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg]
      congr 1
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hpi.le]; norm_num
    rw [← e,h1,← integral_gaussian]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => Real.exp (-β*t^2))
      (by linarith) (ae_of_all _ fun t ht => h3 t (abs_le.mpr ⟨ht.1.le,ht.2⟩))
      (integrable_exp_neg_mul_sq hβ).intervalIntegrable).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hβ) (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have e5 : √(Real.pi/β) = Real.pi*√Real.pi/√(n*p) := by
    have : Real.pi/β = Real.pi^2*Real.pi/(n*p) := by unfold β; field_simp
    rw [this,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq hpi.le]
  have h6 : √Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_le_four]⟩
  rw [e5,le_div_iff₀ (Real.sqrt_pos.mpr h0)] at h4
  rw [le_div_iff₀ (Real.sqrt_pos.mpr h0)]
  have h7 := mul_le_mul_of_nonneg_left h6 hpi.le
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*Real.pi)
  linarith

end OracleCount.ManyFits
