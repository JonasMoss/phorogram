import StringShare.Smooth

/-! # A third of the string's loss is bias

In the local model the string is the least concave majorant of w(t) - t². Its slope error at 0 is
N - (a+b), where (a,b) is the bin of 0 and N the mean slope of w on it. So -(a+b) is the bias and N the
noise. `bias_third` gives their second moments. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringShare
open OracleCount.TautString TautRange GrownNoise
open OracleCount.Penalised.Local (Path)

variable {w : Path} {a b c x t σ τ : ℝ}

/-- The uniform law on [0,1]. -/
abbrev unit : Measure ℝ := volume.restrict (Ioc 0 1)

theorem see_joint : Measurable fun p : ℝ × Path => see p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  have h1 : Measurable fun p : ℝ × Path => (p.1+s, p.2) := by fun_prop
  exact (BrownianRange.eval_joint.comp h1).sub BrownianRange.eval_joint

/-- The law of the path does not depend on the point from which it is seen. -/
theorem see_prod (ν : Measure ℝ) [SFinite ν] :
    MeasurePreserving (fun p : ℝ × Path => (p.1, see p.1 p.2)) (ν.prod motion) (ν.prod motion) :=
  (MeasurePreserving.id ν).skew_product (g := see) see_joint (ae_of_all _ fun x => (see_law x).map_eq)

/-- What holds for the path almost surely, holds for almost all points from which it is seen. -/
theorem ae_see {p : Path → Prop} (h : ∀ᵐ w ∂motion, p w) (ν : Measure ℝ) [SFinite ν] :
    ∀ᵐ w ∂motion, ∀ᵐ x ∂ν, p (see x w) := by
  have h1 : ∀ᵐ q ∂ν.prod motion, p q.2 := Measure.quasiMeasurePreserving_snd.ae h
  have h2 : ∀ᵐ q ∂ν.prod motion, p (see q.1 q.2) := (see_prod ν).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ q ∂motion.prod ν, p (see q.2 q.1) :=
    (Measure.measurePreserving_swap (μ := motion) (ν := ν)).quasiMeasurePreserving.ae h2
  exact Measure.ae_ae_of_ae_prod h3

theorem not_touch : ∀ᵐ w ∂motion, ∀ᵐ x : ℝ, ¬ Touch w x := by
  filter_upwards [ae_see zero_free volume] with w h
  refine h.mono fun x hx => ?_
  rwa [see_touch, add_zero] at hx

theorem noise_meas : AEMeasurable (noise · 0) motion := by
  have h {f : Path → ℝ} (hf : AEMeasurable f motion) : AEMeasurable (fun w => w (f w)) motion :=
    BrownianRange.eval_joint.comp_aemeasurable (hf.prodMk aemeasurable_id)
  exact ((h rgt_meas).sub (h lft_meas)).div (rgt_meas.sub lft_meas)

theorem noise_ae : ∀ᵐ w ∂motion, noise w 0 = slope w 0 + (lft w 0 + rgt w 0) := by
  filter_upwards [motion_tame, zero_free] with w h1 h2
  obtain ⟨h3, h4, -⟩ := line_above h1 h2
  exact noise_eq (h3.trans h4)

theorem noise_cube : MemLp (noise · 0) 3 motion :=
  (memLp_congr_ae noise_ae).2 (slope_cube.add (ends_cube.1.add ends_cube.2))

/-- A bound for everything in the bin. -/
def S (w : Path) : ℝ := |noise w 0| + |lft w 0| + |rgt w 0|

theorem S_cube : MemLp S 3 motion := (noise_cube.abs.add ends_cube.1.abs).add ends_cube.2.abs

theorem S_int : Integrable (fun w => S w^3) motion ∧ Integrable (fun w => S w^2) motion := by
  constructor
  · refine (S_cube.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun w => ?_)
    have : 0 ≤ S w := by unfold S; positivity
    simp [abs_of_nonneg this]
  · exact (S_cube.mono_exponent (by norm_num)).integrable_sq

theorem F_int (σ τ : ℝ) : Integrable (F σ τ · 0) motion := by
  have hm : AEMeasurable (F σ τ · 0) motion :=
    ((aemeasurable_const.sub lft_meas).mul (rgt_meas.sub aemeasurable_const)).mul
      ((noise_meas.const_mul σ).add (((lft_meas.add rgt_meas).sub aemeasurable_const).const_mul τ))
  refine (S_int.1.const_mul (|σ|+|τ|)).mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have h1 : |lft w 0| ≤ S w := by unfold S; linarith [abs_nonneg (noise w 0), abs_nonneg (rgt w 0)]
  have h2 : |rgt w 0| ≤ S w := by unfold S; linarith [abs_nonneg (noise w 0), abs_nonneg (lft w 0)]
  have h3 : |noise w 0| ≤ S w := by unfold S; linarith [abs_nonneg (rgt w 0), abs_nonneg (lft w 0)]
  have h4 : |lft w 0 + rgt w 0| ≤ S w := (abs_add_le _ _).trans (by
    unfold S; linarith [abs_nonneg (noise w 0)])
  have h0 : 0 ≤ S w := (abs_nonneg _).trans h1
  have h5 : |σ*noise w 0 + τ*(lft w 0 + rgt w 0)| ≤ (|σ|+|τ|)*S w := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
  rw [Real.norm_eq_abs]
  simp only [F, zero_sub, sub_zero, mul_zero]
  rw [abs_mul, abs_mul, abs_neg]
  calc _ ≤ (S w * S w)*((|σ|+|τ|)*S w) :=
        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) h0) h5 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem prod_int {f g : Path → ℝ} (hf : AEMeasurable f motion) (hg : AEMeasurable g motion)
    (h1 : ∀ w, |f w| ≤ S w) (h2 : ∀ w, |g w| ≤ S w) : Integrable (fun w => f w * g w) motion := by
  refine S_int.2.mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (h1 w) (h2 w) (abs_nonneg _) ((abs_nonneg _).trans (h1 w))

theorem ab_int : Integrable (fun w => (lft w 0 + rgt w 0)^2) motion ∧
    Integrable (fun w => noise w 0 * (lft w 0 + rgt w 0)) motion ∧
    Integrable (fun w => noise w 0^2) motion ∧ Integrable (fun w => -lft w 0 * rgt w 0) motion := by
  have h1 (w) : |lft w 0| ≤ S w := by unfold S; linarith [abs_nonneg (noise w 0), abs_nonneg (rgt w 0)]
  have h2 (w) : |rgt w 0| ≤ S w := by unfold S; linarith [abs_nonneg (noise w 0), abs_nonneg (lft w 0)]
  have h3 (w) : |noise w 0| ≤ S w := by unfold S; linarith [abs_nonneg (rgt w 0), abs_nonneg (lft w 0)]
  have h4 (w) : |lft w 0 + rgt w 0| ≤ S w := (abs_add_le _ _).trans (by
    unfold S; linarith [abs_nonneg (noise w 0)])
  refine ⟨?_, prod_int noise_meas (lft_meas.add rgt_meas) h3 h4, ?_,
    prod_int lft_meas.neg rgt_meas (fun w => (abs_neg _).trans_le (h1 w)) h2⟩
  · have hm : AEMeasurable (fun w => lft w 0 + rgt w 0) motion := lft_meas.add rgt_meas
    simpa only [sq] using prod_int hm hm h4 h4
  · simpa only [sq] using prod_int noise_meas noise_meas h3 h3

theorem D_zero (σ τ : ℝ) (w : Path) : D σ τ w 0 = σ*(noise w 0*(lft w 0 + rgt w 0)) +
    τ*((lft w 0 + rgt w 0)^2 - 2*(-lft w 0 * rgt w 0)) := by unfold D; ring

theorem D_int (σ τ : ℝ) : Integrable (D σ τ · 0) motion := by
  obtain ⟨h1, h2, -, h4⟩ := ab_int
  simp only [D_zero]
  exact (h2.const_mul σ).add ((h1.sub (h4.const_mul 2)).const_mul τ)

theorem see_FD (h : Tame w) (σ τ x : ℝ) : F σ τ (see x w) 0 = F σ τ w x ∧ D σ τ (see x w) 0 = D σ τ w x := by
  obtain ⟨h1, h2⟩ := see_bin h x
  have h3 : noise (see x w) 0 = noise w x := by
    unfold noise
    rw [h1, h2]
    change (w (x + (rgt w x - x)) - w x - (w (x + (lft w x - x)) - w x))/_ = _
    rw [add_sub_cancel, add_sub_cancel]
    congr 1 <;> ring
  unfold F D
  rw [h1, h2, h3]
  constructor <;> ring

/-- **The derivative of a stationary function has mean 0.** -/
theorem D_mean (σ τ : ℝ) : ∫ w, D σ τ w 0 ∂motion = 0 := by
  have hj : Integrable (fun p : ℝ × Path => D σ τ (see p.1 p.2) 0) (unit.prod motion) :=
    (see_prod unit).integrable_comp_of_integrable ((D_int σ τ).comp_snd unit)
  have h1 : ∫ w, (∫ x in (0:ℝ)..1, D σ τ (see x w) 0) ∂motion = ∫ w, D σ τ w 0 ∂motion := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_integral_swap (f := fun x w => D σ τ (see x w) 0) hj]
    have h2 (x : ℝ) : ∫ w, D σ τ (see x w) 0 ∂motion = ∫ w, D σ τ w 0 ∂motion := by
      have h3 : AEStronglyMeasurable (D σ τ · 0) (motion.map (see x)) :=
        (see_law x).map_eq.symm ▸ (D_int σ τ).aestronglyMeasurable
      rw [← integral_map (see_meas x).aemeasurable h3, (see_law x).map_eq]
    simp only [h2]
    simp
  have h4 : ∫ w, (∫ x in (0:ℝ)..1, D σ τ (see x w) 0) ∂motion =
      ∫ w, (F σ τ (see 1 w) 0 - F σ τ w 0) ∂motion := by
    refine integral_congr_ae ?_
    filter_upwards [motion_tame, not_touch] with w h h'
    simp only [see_FD h]
    exact bin_ftc h h' σ τ
  have h5 : Integrable (fun w => F σ τ (see 1 w) 0) motion :=
    (see_law 1).integrable_comp_of_integrable (F_int σ τ)
  have h6 : ∫ w, F σ τ (see 1 w) 0 ∂motion = ∫ w, F σ τ w 0 ∂motion := by
    have h3 : AEStronglyMeasurable (F σ τ · 0) (motion.map (see 1)) :=
      (see_law 1).map_eq.symm ▸ (F_int σ τ).aestronglyMeasurable
    rw [← integral_map (see_meas 1).aemeasurable h3, (see_law 1).map_eq]
  rw [← h1, h4, integral_sub h5 (F_int σ τ), h6, sub_self]

/-- Bias and noise are uncorrelated, and the bias is twice the mean of |a|b. -/
theorem cross_zero : ∫ w, noise w 0*(lft w 0 + rgt w 0) ∂motion = 0 ∧
    ∫ w, (lft w 0 + rgt w 0)^2 ∂motion = 2 * ∫ w, -lft w 0 * rgt w 0 ∂motion := by
  obtain ⟨h1, h2, -, h4⟩ := ab_int
  have e1 := D_mean 1 0
  have e2 := D_mean 0 1
  simp only [D_zero, one_mul, zero_mul, add_zero, zero_add] at e1 e2
  refine ⟨e1, ?_⟩
  rw [integral_sub h1 (h4.const_mul 2), integral_const_mul] at e2
  linarith

end OracleCount.StringShare
