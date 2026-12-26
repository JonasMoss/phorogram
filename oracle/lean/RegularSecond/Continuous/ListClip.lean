module

public import RegularSecond.Upper.Core
public import RegularSecond.LineGap.Chance

/-! # Truncating squared counts on a grid

The bound is weighted by cell probability, so summing over a grid
costs no factor for its number of cells. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Upper LineGap

variable {f v : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {F h a s u t V B : ℝ}

private theorem moment_count (hf : WeakDensity f) {A : Set ℝ} (hA : MeasurableSet A)
    {t : ℝ} (ht : 2 * |t| ≤ 1) :
    Integrable (fun X : Fin n → ℝ => exp (t * cen f A X)) (sampleLaw f n) ∧
    mgf (cen (n := n) f A) (sampleLaw f n) t ≤ exp (n * t ^ 2 * ∫ x in A, f x) := by
  classical
  have := hf.isProbability_sample n
  have := law1_prob hf
  let g : ℝ → ℝ := A.indicator 1
  let p := ∫ x in A, f x
  have hg : Measurable g := measurable_one.indicator hA
  have hg1 (x : ℝ) : |g x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [g, hx]
  have h0 : ∫ x, g x ∂law1 f = p := by
    rw [integral_indicator_one hA, law1_real hf hA]
  have h1 : ∫ x, g x ^ 2 ∂law1 f = p := by
    have ht (x : ℝ) : g x ^ 2 = g x := by by_cases hx : x ∈ A <;> simp [g,hx]
    simp_rw [ht,h0]
  have eq (X : Fin n → ℝ) : cen f A X = ∑ i, (g (X i) - p) := by
    rw [Finset.sum_sub_distrib]
    simp [cen,g,p,indicator_apply]
  constructor
  · simp_rw [eq]
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      (exp (|t| * (n * (1 + |p|)))) (.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    refine exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    simpa [mul_add] using (Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
      (fun i => |g (X i) - p|) (1 + |p|) fun i _ =>
        (abs_sub _ _).trans (add_le_add_left (hg1 (X i)) _))
  · have h2 := exp_moment_le (μ := law1 f) hg (θ := t) hg1 (by simpa using ht)
    rw [h0,h1] at h2
    rw [mgf]
    simp_rw [eq, Finset.mul_sum, exp_sum]
    have h3 := integral_fintype_prod_eq_pow (ι := Fin n) (μ := law1 f) (f := fun x => exp (t * (g x - p)))
    rw [Fintype.card_fin] at h3
    refine h3.trans_le ((pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) h2 n).trans ?_)
    rw [← exp_natCast_mul, ← mul_assoc]

theorem relative_tail (hf : WeakDensity f) {A : Set ℝ} (ha : MeasurableSet A)
    (hu : 0 < u) (hu1 : 2*u ≤ 1) (hs : 1 ≤ s) (ht : 2*s ≤ u*t)
    (hV : n * u^2 * (∫ x in A, f x) ≤ 1) :
    (sampleLaw f n).real {X | t ≤ |cen f A X|} ≤
      2*exp 1*n*exp (-s) * ∫ x in A, f x := by
  have := hf.isProbability_sample n
  set p := ∫ x in A, f x
  have hp : 0 ≤ p := setIntegral_nonneg ha (fun x _ => hf.nonneg x)
  let Y : (Fin n → ℝ) → ℝ := cen f A
  let Z := fun X => exp (u * Y X) + exp (-u * Y X) - 2
  obtain ⟨i1,h1⟩ := moment_count (n := n) hf ha (t := u) (by rwa [abs_of_pos hu])
  obtain ⟨i2,h2⟩ := moment_count (n := n) hf ha (t := -u) (by rwa [abs_neg,abs_of_pos hu])
  rw [neg_sq] at h2
  have zi : Integrable Z (sampleLaw f n) := (i1.add i2).sub (integrable_const 2)
  have zp : ∀ X, 0 ≤ Z X := by
    intro X
    unfold Z
    linarith [add_one_le_exp (u * Y X),add_one_le_exp (-u * Y X)]
  have hsub : {X | t ≤ |Y X|} ⊆ {X | exp s ≤ Z X} := by
    intro X hX
    change t ≤ |Y X| at hX
    change exp s ≤ Z X
    have h0 : 2 ≤ exp s := by linarith [add_one_le_exp s]
    have he : exp s + 2 ≤ exp (u*|Y X|) := by
      calc _ ≤ exp s * exp s := by nlinarith
        _ = exp (2*s) := by rw [two_mul,exp_add]
        _ ≤ _ := exp_le_exp.mpr (ht.trans (mul_le_mul_of_nonneg_left hX hu.le))
    unfold Z
    rcases le_total 0 (Y X) with h|h
    · rw [abs_of_nonneg h] at he
      linarith [exp_pos (-u*Y X)]
    · rw [abs_of_nonpos h,mul_neg,← neg_mul] at he
      linarith [exp_pos (u*Y X)]
  have hz := mul_meas_ge_le_integral_of_nonneg (.of_forall zp) zi (exp s)
  have he : exp (n*u^2*p) - 1 ≤ exp 1 * (n*p) := by
    set q := n*u^2*p
    have hq : exp q ≤ exp 1 := exp_le_exp.mpr hV
    have hq1 : q ≤ n*p := by
      have h : u^2 ≤ 1 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h) hp
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-q)) (exp_pos q).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hh
    nlinarith [mul_le_mul hq hq1 (by unfold q; positivity) (exp_pos _).le]
  have hb : (∫ X, Z X ∂sampleLaw f n) ≤ 2 * exp 1 * (n*p) := by
    have i12 : Integrable (fun X => exp (u * cen f A X) + exp (-u * cen f A X))
        (sampleLaw f n) := i1.add i2
    unfold Z Y
    rw [integral_sub i12 (integrable_const _),integral_add i1 i2,integral_const,
      probReal_univ,one_smul]
    unfold mgf at h1 h2
    linarith
  refine (measureReal_mono hsub).trans ?_
  apply le_of_mul_le_mul_left _ (exp_pos s)
  refine hz.trans (hb.trans_eq ?_)
  rw [exp_neg]
  field_simp

theorem clip_grid (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hh : 0 < h)
    (hB : 1 ≤ B) (hb : n*h*F ≤ B^2) (hs : 1 ≤ s) (J : Finset ℤ) (a : ℝ) :
    (sampleLaw f n).real {X | ∃ j ∈ J, 4*s*B ≤ |cen f (cell h a j) X|} ≤
      2*exp 1*n*exp (-s) := by
  have := hf.isProbability_sample n
  have hb0 : 0 < B := by linarith
  let u := 1/(2*B)
  have hu : 0 < u := by unfold u; positivity
  have hu1 : 2*u ≤ 1 := by unfold u; field_simp; linarith
  have ht : 2*s ≤ u*(4*s*B) := by unfold u; field_simp; norm_num
  have hv (j) : n*u^2 * (∫ x in cell h a j, f x) ≤ 1 := by
    have hmass : (∫ x in cell h a j, f x) ≤ h*F := by
      refine (setIntegral_mono_on hf.integrable.integrableOn
        (integrableOn_const (volume_cell_ne_top j)) (measurableSet_cell h a j)
        (fun x _ => hF x)).trans_eq ?_
      rw [setIntegral_const,smul_eq_mul,cell,Real.volume_real_Ioc_of_le (by linarith)]
      ring
    calc _ ≤ n*u^2*(h*F) := by gcongr
      _ = (n*h*F) / (4*B^2) := by unfold u; field_simp; ring
      _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hm := hasSum_mass (h := h) (a := a) hh hf.integrable
  rw [hf.mass] at hm
  rw [show {X : Fin n → ℝ | ∃ j ∈ J, 4*s*B ≤ |cen f (cell h a j) X|} =
    ⋃ j ∈ J, {X | 4*s*B ≤ |cen f (cell h a j) X|} by ext; simp]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j (_ : j ∈ J) =>
    relative_tail hf (measurableSet_cell h a j) hu hu1 hs ht (hv j)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity)
    (sum_le_hasSum J (fun j _ => mass_nonneg hf.nonneg j) hm)

end OracleCount.RegularSecond.Continuous
