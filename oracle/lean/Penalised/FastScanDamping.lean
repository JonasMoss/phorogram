module
public import Penalised.FastScanSplit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Uniform exponential estimates on one unit of a pinned coordinate. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanDamping
open Filter MeasureTheory ProbabilityTheory Set Real OracleCount.Penalised.Local
open ScanSplit ScanRecords
open scoped NNReal

variable {j D k : ℝ}

def damp (k m x : ℝ) := exp (-(k/2)*|x+m|)

theorem damp_mass (hk : 0 < k) (m : ℝ) :
    (∫ x, damp k m x) = 4/k := by
  unfold damp
  rw [integral_add_right_eq_self (fun x => exp (-(k/2)*|x|)) m,
    integral_comp_abs (f := fun x => exp (-(k/2)*x)),
    integral_exp_mul_Ioi (by linarith),mul_zero,exp_zero]
  field_simp
  ring

theorem damp_height (hj : 0 < j) (hd : 0 < D) (hk : 0 < k) (m : ℝ) :
    (∫ W, damp k m (height j D W) ∂wiener) ≤ 4/k / √(min j D) := by
  have hp := lt_min hj hd
  let V := varianceAt j D
  have hv : 0 < V := (half_pos hp).trans_le (variance_lower hj hd)
  have hn : V.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have ht : Integrable (damp k m) := by
    by_contra h
    exact (by positivity : 0 < 4/k).ne ((integral_undef h).symm.trans (damp_mass hk m))
  have hh := (height_law hj hd).integral_comp (f := damp k m)
    (by apply Measurable.aestronglyMeasurable; unfold damp; fun_prop)
  rw [integral_gaussianReal_eq_integral_smul hn] at hh
  refine hh.trans_le ?_
  rw [div_eq_inv_mul,← damp_mass hk m,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun x =>
    mul_nonneg (gaussianPDFReal_nonneg ..) (exp_pos _).le)) (ht.const_mul _) ?_
  filter_upwards with x
  simp only [smul_eq_mul,gaussianPDFReal_def,Real.coe_toNNReal _ hv.le]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hmin : min j D ≤ 2*π*V := by
    have hv' : min j D / 2 ≤ V := variance_lower hj hd
    nlinarith [Real.pi_gt_three]
  refine le_trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_))
    (by simpa using one_div_le_one_div_of_le (sqrt_pos.mpr hp) (sqrt_le_sqrt hmin))
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

def peakExp (k : ℝ) (W : Path) := exp (k * peak 0 1 W)

theorem peakExp_bound (k : ℝ) :
    Integrable (peakExp k) wiener ∧ (∫ W, peakExp k W ∂wiener) ≤ 2*exp (k^2/2) := by
  unfold peakExp
  simpa using peak_moment zero_lt_one k

def envelope (k j D : ℝ) (W : Path) :=
  peakExp k (scaledPath (fun t : ℝ≥0 => fun X : Path => X t) j D W) +
  peakExp k (scaledPath (-(fun t : ℝ≥0 => fun X : Path => X t)) j D W)

theorem envelope_bound (hj : 0 ≤ j) (hd : 0 < D) (k : ℝ) :
    Integrable (envelope k j D) wiener ∧
      (∫ W, envelope k j D W ∂wiener) ≤ 4*exp (k^2/2) := by
  have aux {B : ℝ≥0 → Path → ℝ} (h : IsBrownianReal B wiener) :
      HasLaw (scaledPath B j D) wiener wiener :=
    ⟨scaledPath_aemeasurable h hj hd,scaledPath_map h hj hd⟩
  obtain ⟨hi,hu⟩ := peakExp_bound k
  have h₁ := aux wiener_brownian
  have h₂ := aux wiener_brownian.neg
  have i₁ := h₁.integrable_comp hi
  have i₂ := h₂.integrable_comp hi
  refine ⟨i₁.add i₂,?_⟩
  unfold envelope
  erw [integral_add i₁ i₂,h₁.integral_comp hi.aestronglyMeasurable,
    h₂.integral_comp hi.aestronglyMeasurable]
  linarith

theorem envelope_controls (hj : 0 ≤ j) (hd : 0 < D) (hk : 0 < k) :
    ∀ᵐ W ∂wiener, ∀ t ∈ Icc 0 D,
      exp (k*(|W (j+t)-W j| / √D)) ≤ envelope k j D W := by
  filter_upwards [scaledPath_ae wiener_brownian hj hd,
    scaledPath_ae wiener_brownian.neg hj hd] with W h₁ h₂ t ht
  have hp := div_nonneg ht.1 hd.le
  have hu := (div_le_one hd).mpr ht.2
  have he : j+D*(t/D) = j+t := by rw [mul_div_cancel₀ _ hd.ne']
  have hh := add_nonneg hj ht.1
  specialize h₁ _ hp
  specialize h₂ _ hp
  simp only [he,Real.coe_toNNReal _ hh,Real.coe_toNNReal _ hj,Pi.neg_apply] at h₁ h₂
  unfold envelope peakExp
  rcases le_total 0 (W (j+t)-W j) with h|h
  · refine le_add_of_le_of_nonneg (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hk.le)) (exp_pos _).le
    rw [abs_of_nonneg h,← h₁]
    simpa using le_peak _ 0 hp hu
  refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ hk.le))
  rw [abs_of_nonpos h,show -(W (j+t)-W j) = -W (j+t) - -W j by ring,← h₂]
  simpa using le_peak _ 0 hp hu


def both (k : ℝ) (W : Path) := peakExp k W + peakExp k (-W)

theorem both_meas (k : ℝ) : Measurable (both k) := by
  have h : Measurable (peakExp k) := continuous_exp.measurable.comp
    ((measurable_peak 0 1).const_mul k)
  exact h.add (h.comp (by fun_prop : Measurable (fun W : Path => -W)))

theorem both_controls (hk : 0 < k) (W : Path) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    exp (k*|W t|) ≤ both k W := by
  unfold both peakExp
  rcases le_total 0 (W t) with h|h
  · rw [abs_of_nonneg h]
    refine le_add_of_le_of_nonneg (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hk.le)) (exp_pos _).le
    simpa using le_peak W 0 ht.1 ht.2
  rw [abs_of_nonpos h]
  refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ hk.le))
  simpa using le_peak (-W) 0 ht.1 ht.2

theorem both_le {B : ℝ} (hk : 0 < k) (W : Path)
    (h : ∀ t ∈ Icc (0:ℝ) 1, exp (k*|W t|) ≤ B) :
    both k W ≤ 2*B := by
  obtain ⟨s,hs,he⟩ := peak_at W 0 zero_le_one
  obtain ⟨t,ht,hf⟩ := peak_at (-W) 0 zero_le_one
  unfold both peakExp
  simp only [he,hf,zero_mul,add_zero,neg_apply]
  rw [two_mul]
  exact add_le_add ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_abs_self _) hk.le)).trans (h s hs))
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs _) hk.le)).trans (h t ht))

theorem post_le (hj : 0 ≤ j) (hd : 1 ≤ D) (hk : 0 < k) :
    ∀ᵐ W ∂wiener, both k (post j D W) ≤
      2 * (envelope (2*k) j 1 W + envelope (2*k) j D W) := by
  have hp := zero_lt_one.trans_le hd
  filter_upwards [envelope_controls hj zero_lt_one (show 0 < 2*k by positivity),
    envelope_controls hj hp (show 0 < 2*k by positivity)] with W h₁ h₂
  refine both_le hk _ fun t ht => ?_
  specialize h₁ t ht
  rw [sqrt_one,div_one] at h₁
  specialize h₂ D ⟨hp.le,le_rfl⟩
  have hx : t/D*|W (j+D)-W j| ≤ |W (j+D)-W j|/√D := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hp (sqrt_pos.mpr hp),mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _ ) |>.trans_eq (mul_comm _ _)
    have hu : √D ≤ D := by nlinarith [sq_sqrt hp.le,one_le_sqrt.mpr hd]
    exact (mul_le_of_le_one_left (sqrt_nonneg D) ht.2).trans hu
  have he : probe D t = t := by simp [probe,max_eq_left ht.1,min_eq_left (ht.2.trans hd)]
  have hy : |post j D W t| ≤ |W (j+t)-W j| + |W (j+D)-W j|/√D := by
    simp only [post,ContinuousMap.coe_mk,he]
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul,abs_of_nonneg (div_nonneg ht.1 hp.le)]
    exact hx
  refine le_trans ?_ (add_le_add h₁ h₂)
  rcases le_total |W (j+t)-W j| (|W (j+D)-W j|/√D) with h|h
  · exact le_add_of_nonneg_of_le (exp_pos _).le
      (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hy hk.le]))
  exact le_add_of_le_of_nonneg (exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hy hk.le])) (exp_pos _).le

theorem post_bound (hj : 0 ≤ j) (hd : 1 ≤ D) (hk : 0 < k) :
    Integrable (both k ∘ post j D) wiener ∧
      (∫ W, both k (post j D W) ∂wiener) ≤ 16*exp ((2*k)^2/2) := by
  obtain ⟨i₁,h₁⟩ := envelope_bound hj zero_lt_one (2*k)
  obtain ⟨i₂,h₂⟩ := envelope_bound hj (zero_lt_one.trans_le hd) (2*k)
  have hi := (i₁.add i₂).const_mul 2
  have hni : Integrable (both k ∘ post j D) wiener :=
    hi.mono_nonneg ((both_meas k).comp (post_meas j D)).aestronglyMeasurable
      (Eventually.of_forall fun _ => add_nonneg (exp_pos _).le (exp_pos _).le)
      (post_le hj hd hk)
  refine ⟨hni,(integral_mono_ae hni hi (post_le hj hd hk)).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add i₁ i₂]
  linarith

end OracleCount.Penalised.Extreme.Fast.ScanDamping
