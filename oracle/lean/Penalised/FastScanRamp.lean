module
public import Penalised.FastScanGaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Translating a Wiener path by one linear ramp only changes one
Gaussian coordinate. We bound the density ratio on the source event. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanRamp
open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Penalised.Local
open scoped NNReal

def ramp (o b δ : ℝ) (W : Path) : Path :=
  ⟨fun t => W t + δ * min (max (t-o) 0) b / b, by fun_prop⟩

def increment (o b : ℝ) (W : Path) := W (o+b) - W o

def residual (o b : ℝ) (W : Path) : Path :=
  ⟨fun t => W (max t 0) - min (max (t-o) 0) b / b * increment o b W, by fun_prop⟩

variable {o b δ A : ℝ}

theorem ramp_meas (o b δ : ℝ) : Measurable (ramp o b δ) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [ramp,ContinuousMap.coe_mk]
  exact (ContinuousMap.measurable_eval t).add_const _

theorem increment_meas (o b : ℝ) : Measurable (increment o b) := by
  unfold increment
  fun_prop

theorem residual_meas (o b : ℝ) : Measurable (residual o b) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [residual,increment,ContinuousMap.coe_mk]
  fun_prop

theorem ramp_add (o b δ x : ℝ) (W : Path) :
    ramp o b δ (ramp o b x W) = ramp o b (δ+x) W := by
  ext t
  simp only [ramp,ContinuousMap.coe_mk]
  ring

theorem increment_ramp (hb : 0 < b) (o δ : ℝ) (W : Path) :
    increment o b (ramp o b δ W) = increment o b W + δ := by
  simp only [increment,ramp,ContinuousMap.coe_mk,add_sub_cancel_left,sub_self,
    max_eq_left hb.le,min_self,max_self,min_eq_left hb.le,mul_zero,zero_div,add_zero,
    mul_div_cancel_right₀ _ hb.ne']
  ring

theorem increment_residual (ho : 0 ≤ o) (hb : 0 < b) (W : Path) :
    increment o b (residual o b W) = 0 := by
  simp only [increment,residual,ContinuousMap.coe_mk,add_sub_cancel_left,sub_self,
    max_eq_left (add_nonneg ho hb.le),max_eq_left ho,max_eq_left hb.le,min_self,max_self,
    min_eq_left hb.le,div_self hb.ne',zero_div,zero_mul,one_mul]
  ring

theorem increment_law (ho : 0 ≤ o) (hb : 0 < b) :
    HasLaw (increment o b) (gaussianReal 0 b.toNNReal) wiener := by
  let a : ℝ≥0 := ⟨o,ho⟩
  have h := (wiener_brownian.toIsPreBrownianReal.shift a).hasLaw_eval b.toNNReal
  refine h.congr (Eventually.of_forall fun W => ?_)
  symm
  change W ((a+b.toNNReal : ℝ≥0) : ℝ) - W a = W (o+b) - W o
  rw [NNReal.coe_add, Real.coe_toNNReal _ hb.le]
  rfl

private theorem joint (ho : 0 ≤ o) (hb : 0 < b) :
    IsGaussianProcess (Sum.elim (fun t : ℝ => fun W => residual o b W t)
      (fun _ : Unit => increment o b)) wiener := by
  apply wiener_brownian.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
  let a : ℝ≥0 := ⟨o,ho⟩
  let d : ℝ≥0 := ⟨o+b,add_nonneg ho hb.le⟩
  rintro (t|_)
  · let s : ℝ≥0 := ⟨max t 0, le_max_right ..⟩
    exact ⟨{s,a,d},
      { toFun x := x ⟨s,by simp⟩ -
          min (max (t-o) 0) b / b * (x ⟨d,by simp⟩ - x ⟨a,by simp⟩)
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },by intro; rfl⟩
  exact ⟨{a,d},
    { toFun x := x ⟨d,by simp⟩ - x ⟨a,by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring },by intro; rfl⟩

private theorem L2 {t : ℝ} (ht : 0 ≤ t) : MemLp (fun W : Path => W t) 2 wiener :=
  (wiener_brownian.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ⟨t,ht⟩).memLp_two

private theorem cov_inc (ho : 0 ≤ o) (hb : 0 < b) {s : ℝ} (hs : 0 ≤ s) :
    cov[increment o b, fun W => W s; wiener] = min (o+b) s - min o s := by
  have h := wiener_brownian.toIsPreBrownianReal
  have hd := add_nonneg ho hb.le
  unfold increment
  rw [covariance_fun_sub_left (L2 hd) (L2 ho) (L2 hs)]
  erw [h.covariance_eval ⟨o+b,hd⟩ ⟨s,hs⟩,h.covariance_eval ⟨o,ho⟩ ⟨s,hs⟩]
  rfl

private theorem cov_zero (ho : 0 ≤ o) (hb : 0 < b) (t : ℝ) :
    cov[fun W => residual o b W t, increment o b; wiener] = 0 := by
  have hd := add_nonneg ho hb.le
  have hi : MemLp (increment o b) 2 wiener := (L2 hd).sub (L2 ho)
  have hv : cov[increment o b,increment o b;wiener] = b := by
    change cov[increment o b, fun W => W (o+b)-W o; wiener] = b
    rw [covariance_fun_sub_right hi (L2 hd) (L2 ho),cov_inc ho hb hd,cov_inc ho hb ho,
      min_self,min_self,min_eq_left (le_add_of_nonneg_right hb.le),
      min_eq_right (le_add_of_nonneg_right hb.le)]
    ring
  rw [covariance_comm]
  simp only [residual,ContinuousMap.coe_mk]
  rw [covariance_fun_sub_right hi (L2 (le_max_right t 0)) (hi.const_mul _),
    covariance_const_mul_right,hv,cov_inc ho hb (le_max_right ..),div_mul_cancel₀ _ hb.ne']
  rcases le_total t o with ht|ht
  · have h := max_le ht ho
    rw [min_eq_right (h.trans (le_add_of_nonneg_right hb.le)),min_eq_right h,
      max_eq_right (sub_nonpos.mpr ht),min_eq_left hb.le,sub_self,sub_zero]
  rw [max_eq_left (ho.trans ht),min_eq_left ht,max_eq_left (sub_nonneg.mpr ht)]
  rcases le_total (o+b) t with h|h
  · rw [min_eq_left h,min_eq_right (by linarith : b ≤ t-o)]
    ring
  rw [min_eq_right h,min_eq_left (by linarith : t-o ≤ b),sub_self]

theorem independent (ho : 0 ≤ o) (hb : 0 < b) :
    IndepFun (residual o b) (increment o b) wiener := by
  have hi : IndepFun (fun W : Path => fun t : ℝ => residual o b W t)
      (fun W => fun _ : Unit => increment o b W) wiener := by
    exact IsGaussianProcess.indepFun_of_covariance_eq_zero (joint ho hb)
      (fun t => ((ContinuousMap.measurable_eval t).comp (residual_meas o b)).aemeasurable)
      (fun _ => (increment_meas o b).aemeasurable) (fun t _ => cov_zero ho hb t)
  have hm : Measurable[MeasurableSpace.comap
      (fun W : Path => fun t => residual o b W t) inferInstance] (residual o b) := by
    let : MeasurableSpace Path := MeasurableSpace.comap
      (fun W : Path => fun t => residual o b W t) inferInstance
    have hm : Measurable (fun W : Path => fun t => residual o b W t) :=
      measurable_iff_comap_le.mpr le_rfl
    exact ContinuousMap.measurable_iff_eval.mpr fun t => (measurable_pi_apply t).comp hm
  have hi' := hi.comp measurable_id (measurable_pi_apply ())
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left
    ((IndepFun_iff_Indep _ _ _).mp hi') (measurable_iff_comap_le.mp hm))

theorem decomposition (ho : 0 ≤ o) (hb : 0 < b) {F : Path → ENNReal} (hf : Measurable F) :
    (∫⁻ W, F W ∂wiener) =
      ∫⁻ W, ∫⁻ x, ENNReal.ofReal (ScanPassage.phi b x) *
        F (ramp o b x (residual o b W)) ∂volume ∂wiener := by
  let U := fun p : Path × ℝ => F (ramp o b p.2 p.1)
  have hu : Measurable U := by
    refine hf.comp (ContinuousMap.measurable_iff_eval.mpr fun t => ?_)
    exact ((ContinuousMap.measurable_eval t).comp measurable_fst).add
      ((measurable_snd.mul_const _).div_const _)
  have h := IndepFun.hasLaw_prod (hasLaw_map (P := wiener) (residual_meas o b).aemeasurable)
    (increment_law ho hb) (independent ho hb)
  calc
    _ = ∫⁻ W, F (shift 0 W) ∂wiener := ((stationary_shift 0).lintegral_comp hf).symm
    _ = ∫⁻ W, U (residual o b W,increment o b W) ∂wiener := by
      refine lintegral_congr_ae ?_
      filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hw
      change W 0 = 0 at hw
      refine congrArg F ?_
      ext t
      simp only [shift,ramp,residual,ContinuousMap.coe_mk,Nat.cast_zero,hw,add_zero]
      ring
    _ = _ := by
      rw [h.lintegral_comp hu.aemeasurable,lintegral_prod U hu.aemeasurable,
        lintegral_map hu.lintegral_prod_right' (residual_meas o b)]
      refine lintegral_congr fun W => ?_
      rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hb).ne',
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..)
          (show Measurable (fun y => U (residual o b W,y)) from
            hu.comp measurable_prodMk_left)]
      simp only [Pi.mul_apply,ScanPassage.phi_eq hb,gaussianPDF_def,U]


theorem density_lower (hb : 0 < b) {x : ℝ} (hx : |x| ≤ A) (δ : ℝ) :
    exp (-(2*|δ| * A+δ^2)/(2*b)) * ScanPassage.phi b x ≤ ScanPassage.phi b (δ+x) := by
  unfold ScanPassage.phi
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  rw [← add_div]
  have h : δ*x ≤ |δ| * A :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- A lower bound on the translated event. Only the increment on the
ramp itself must be bounded on the source event. -/
theorem translate (ho : 0 ≤ o) (hb : 0 < b) {E F : Set Path}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hsub : ramp o b δ '' E ⊆ F)
    (hA : ∀ W ∈ E, |W (o+b) - W o| ≤ A) :
    exp (-(2*|δ| * A+δ^2)/(2*b)) * wiener.real E ≤ wiener.real F := by
  let c := exp (-(2*|δ| * A+δ^2)/(2*b))
  suffices h : ENNReal.ofReal c * wiener E ≤ wiener F by
    have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ c from (exp_pos _).le)] at h'
  rw [← lintegral_indicator_one hE,← lintegral_indicator_one hF,
    decomposition ho hb (show Measurable (E.indicator (1 : Path → ENNReal)) from
      measurable_const.indicator hE),
    decomposition ho hb (show Measurable (F.indicator (1 : Path → ENNReal)) from
      measurable_const.indicator hF),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun W => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  conv_rhs => rw [← lintegral_add_left_eq_self _ δ]
  refine lintegral_mono fun x => ?_
  by_cases hx : ramp o b x (residual o b W) ∈ E
  · have ht := hsub (mem_image_of_mem (ramp o b δ) hx)
    rw [ramp_add] at ht
    have hu : |increment o b (ramp o b x (residual o b W))| ≤ A := hA _ hx
    rw [increment_ramp hb,increment_residual ho hb,zero_add] at hu
    rw [indicator_of_mem hx,indicator_of_mem ht,Pi.one_apply,Pi.one_apply,mul_one,mul_one,
      ← ENNReal.ofReal_mul (show 0 ≤ c from (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (density_lower hb hu δ)
  simp only [indicator_of_notMem hx,mul_zero,zero_le]

theorem image_meas (o b δ : ℝ) {E : Set Path} (hE : MeasurableSet E) :
    MeasurableSet (ramp o b δ '' E) := by
  have inv (x : ℝ) (W : Path) : ramp o b (-x) (ramp o b x W) = W := by
    rw [ramp_add,neg_add_cancel]
    ext t
    simp [ramp]
  have he : ramp o b δ '' E = ramp o b (-δ) ⁻¹' E := by
    ext W
    constructor
    · rintro ⟨X,hX,rfl⟩
      rwa [mem_preimage,inv]
    intro h
    exact ⟨_,h,by simpa using inv (-δ) W⟩
  rw [he]
  exact hE.preimage (ramp_meas ..)

theorem ramp_left {t : ℝ} (ht : t ≤ o) (hb : 0 ≤ b) (δ : ℝ) (W : Path) :
    ramp o b δ W t = W t := by
  simp [ramp,max_eq_right (sub_nonpos.mpr ht),min_eq_left hb]

theorem ramp_right {t : ℝ} (ht : o+b ≤ t) (hb : 0 < b) (δ : ℝ) (W : Path) :
    ramp o b δ W t = W t + δ := by
  have h : b ≤ max (t-o) 0 := le_max_of_le_left (by linarith)
  simp only [ramp,ContinuousMap.coe_mk,min_eq_right h,mul_div_cancel_right₀ _ hb.ne']

/-- A translation of height δ between two disjoint margins of width b. -/
def bump (o p b δ : ℝ) : Path → Path := ramp p b (-δ) ∘ ramp o b δ

variable {p t : ℝ}

theorem bump_meas (o p b δ : ℝ) : Measurable (bump o p b δ) :=
  (ramp_meas ..).comp (ramp_meas ..)

theorem bump_plateau (hb : 0 < b) (ht : t ∈ Icc (o+b) p) (δ : ℝ) (W : Path) :
    bump o p b δ W t = W t + δ := by
  rw [bump,Function.comp_apply,ramp_left ht.2 hb.le,ramp_right ht.1 hb]

theorem bump_outside (hb : 0 < b) (hop : o+b ≤ p)
    (ht : t ∉ Ioo o (p+b)) (δ : ℝ) (W : Path) :
    bump o p b δ W t = W t := by
  rw [bump,Function.comp_apply]
  rcases le_or_gt t o with h|h
  · rw [ramp_left (show t ≤ p by linarith) hb.le,ramp_left h hb.le]
  have h' : p+b ≤ t := le_of_not_gt (fun h' => ht ⟨h,h'⟩)
  rw [ramp_right h' hb,ramp_right (show o+b ≤ t by linarith) hb]
  ring

theorem translate_pair (ho : 0 ≤ o) (hb : 0 < b) (hop : o+b ≤ p)
    {E F : Set Path} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hsub : bump o p b δ '' E ⊆ F)
    (hA : ∀ W ∈ E, |W (o+b) - W o| ≤ A ∧ |W (p+b) - W p| ≤ A) :
    exp (-(2*|δ| * A+δ^2)/b) * wiener.real E ≤ wiener.real F := by
  have hI := image_meas o b δ hE
  have h₁ := translate ho hb hE hI (Subset.refl _) (fun W hW => (hA W hW).1)
  have h₂ : exp (-(2*|-δ| * A+(-δ)^2)/(2*b)) * wiener.real (ramp o b δ '' E) ≤
      wiener.real F := by
    apply translate (o := p) (by linarith) hb hI hF
    · rw [image_image]
      exact hsub
    rintro _ ⟨W,hW,rfl⟩
    rw [ramp_right (show o+b ≤ p+b by linarith) hb,ramp_right hop hb,add_sub_add_right_eq_sub]
    exact (hA W hW).2
  rw [abs_neg,neg_sq] at h₂
  refine le_trans ?_ h₂
  rw [show -(2*|δ| * A+δ^2)/b = -(2*|δ| * A+δ^2)/(2*b) +
    -(2*|δ| * A+δ^2)/(2*b) by ring,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (exp_pos _).le

/-- Leave independent exterior data fixed. The source may be measurable
only in the completion. The target is evaluated by outer measure. -/
theorem translate_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ho : 0 ≤ o) (hb : 0 < b) (hop : o+b ≤ p)
    {E F : Set (Ω × Path)} (hE : NullMeasurableSet E (μ.prod wiener))
    (hsub : ∀ q ∈ E, (q.1, bump o p b δ q.2) ∈ F)
    (hA : ∀ q ∈ E, |q.2 (o+b) - q.2 o| ≤ A ∧ |q.2 (p+b) - q.2 p| ≤ A) :
    exp (-(2*|δ| * A+δ^2)/b) * (μ.prod wiener).real E ≤ (μ.prod wiener).real F := by
  let c := exp (-(2*|δ| * A+δ^2)/b)
  suffices h : ENNReal.ofReal c * (μ.prod wiener) E ≤ (μ.prod wiener) F by
    have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ c from (exp_pos _).le)] at h'
  obtain ⟨S, hS, hm, he⟩ := hE.exists_measurable_subset_ae_eq
  let T := toMeasurable (μ.prod wiener) F
  have ht : MeasurableSet T := measurableSet_toMeasurable ..
  have het : (μ.prod wiener) T = (μ.prod wiener) F := measure_toMeasurable ..
  rw [← measure_congr he,← het,Measure.prod_apply hm,Measure.prod_apply ht,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have h : c * wiener.real (Prod.mk ω ⁻¹' S) ≤ wiener.real (Prod.mk ω ⁻¹' T) := by
    refine translate_pair ho hb hop (hm.preimage measurable_prodMk_left)
      (ht.preimage measurable_prodMk_left) ?_ (fun W hW => hA (ω,W) (hS hW))
    rintro _ ⟨W,hW,rfl⟩
    exact subset_toMeasurable _ _ (hsub (ω,W) (hS hW))
  have h' := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul (show 0 ≤ c from (exp_pos _).le),ofReal_measureReal,
    ofReal_measureReal] at h'

end OracleCount.Penalised.Extreme.Fast.ScanRamp
