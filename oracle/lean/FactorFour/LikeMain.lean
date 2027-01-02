module
public import FactorFour.LikeGain
import Mathlib.Tactic

/-! Likelihood. With a fixed number of fitted bins the expected gap between test and training
score is four times the extra Kullback-Leibler loss caused by fitting. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot Information
variable {k n : ℕ} {w : ℝ} {s t : Fin (k+1) → ℝ} {f : ℝ → ℝ}
    {T : (Fin n → ℝ) → Fin (k+1) → ℝ}

/-- Mixing raises the training score by at most 2/n. -/
theorem mix_cost (hw : 0 < w) (ht : t ∈ Cuts k w) (hn : 2 ≤ n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    logScore X (mix n (fitted X t)) ≤ logScore X (fitted X t) + 2/n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le two_pos hn'
  have hr0 : 0 < 1/(n:ℝ) := by positivity
  have h1 : -(2/(n:ℝ)) ≤ Real.log (1-1/n) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
    have : 1 - (1-1/(n:ℝ))⁻¹ + 2/n = (n-2)/(n*(n-1)) := by
      have : (n:ℝ)-1 ≠ 0 := by linarith
      have : 1-1/(n:ℝ) ≠ 0 := by linarith
      field_simp; ring
    have : 0 ≤ ((n:ℝ)-2)/(n*(n-1)) := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  rw [logScore_mix hw ht hX,fitted,logScore_step hw.le ht fun _ => rfl]
  have hi (i : Fin k) : (Real.log (freq X t i / width t i) - 2/n) * freq X t i ≤
      Real.log (rate X t i) * freq X t i := by
    rcases (freq_nonneg X t i).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    have hc := div_pos h0 (width_pos hw ht i)
    have h2 : (1-1/(n:ℝ)) * (freq X t i / width t i) ≤ rate X t i := by
      unfold rate mixed; linarith
    have h3 := Real.log_le_log (mul_pos (by linarith) hc) h2
    rw [Real.log_mul (by linarith) hc.ne'] at h3
    linarith
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  simp only [sub_mul] at h2
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,freq_sum hw.le ht (by omega) hX] at h2
  change _ ≤ -∑ i, Real.log (freq X t i / width t i) * freq X t i + _
  linarith

/-- Cuts that are nearly best for the plain likelihood are nearly best after mixing. -/
theorem mix_near (hw : 0 < w) (hn : 2 ≤ n) {o : ℝ} (hT : LogFits w o T) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (ht : t ∈ Cuts k w) :
    logGain f s X t ≤ logGain f s X (T X) + (o + 2/n) := by
  have hn0 : 0 < n := by omega
  have h1 := mix_cost hw (hT.mem X) hn hX
  have h2 : logScore X (fitted X (T X)) ≤ logScore X (fitted X t) + o := hT.near X t ht
  have hs : ∑ i, rate X t i * width t i = 1 := by
    have h (i) : rate X t i * width t i = (1-1/n)*freq X t i + 1/n*width t i := by
      have := (width_pos hw ht i).ne'
      unfold rate mixed; field_simp
    simp only [h]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,freq_sum hw.le ht hn0 hX,
      width_sum ht]
    ring
  have h3 := fitted_best_log hw ht hn0 hX (rate_pos hw ht hn0 X) hs
  rw [logScore_step hw.le ht (g := step t (rate X t)) fun _ => rfl,← logScore_mix hw ht hX] at h3
  unfold logGain
  linarith

theorem log_rate_int (hw : 0 < w) (hn : 0 < n) (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {p : (Fin n → ℝ) → ℝ} (hp : Measurable p)
    (hp1 : ∀ X, |p X| ≤ 1) (i : Fin k) :
    Integrable (fun X => Real.log (rate X (T X) i) * p X) μ := by
  have hc (j) : Measurable fun X => T X j := (measurable_pi_apply j).comp hT
  have hr : Measurable fun X => rate X (T X) i := by
    unfold rate mixed width
    exact (((freq_meas hw.le hT hm i).div ((hc _).sub (hc _))).const_mul _).add_const _
  refine (integrable_const (|Real.log (1/n)| + |Real.log (1/w+1)|)).mono'
    (hr.log.mul hp).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  obtain ⟨h1,h2⟩ := rate_bounds hw (hm X) hn X i
  have h3 := Real.log_le_log (share hn).1 h1
  have h4 := Real.log_le_log (rate_pos hw (hm X) hn X i) h2
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hp1 X)).trans ?_
  have a := neg_abs_le (Real.log (1/n))
  have b := le_abs_self (Real.log (1/w+1))
  have c := abs_nonneg (Real.log (1/n))
  have d := abs_nonneg (Real.log (1/w+1))
  rw [abs_le]; constructor <;> linarith

theorem logRisk_int (hf : Density f) (hw : 0 < w) (hn : 0 < n) (hT : Measurable T)
    (hm : ∀ X, T X ∈ Cuts k w) : Integrable (fun X => logRisk f s X (T X)) (sampleLaw f n) := by
  have := hf.prob
  unfold logRisk
  simp only [kl_mix hf hw (hm _) hn]
  refine Integrable.sub (Integrable.add (integrable_finsetSum _ fun i _ =>
    log_rate_int hw hn hT hm ?_ (fun X => mass_abs hf hw.le (hm X) i) i).neg (integrable_const _))
    (integrable_const _)
  simp only [mass_eq hf hw.le (hm _)]
  have hF : Measurable (F f) := (prim_cont hf.h1.dens.cont).measurable
  exact (hF.comp ((measurable_pi_apply _).comp hT)).sub (hF.comp ((measurable_pi_apply _).comp hT))

/-- The training score of the fixed best histogram is unbiased. -/
theorem log_reference (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => logScore X (average f s)) (sampleLaw f n) ∧
    (∫ X : Fin n → ℝ, logScore X (average f s) ∂sampleLaw f n) = logTest f (average f s) := by
  have := hf.prob
  have hi (i : Fin k) : Integrable (fun X : Fin n → ℝ => freq X s i) (sampleLaw f n) := by
    simp only [freq_cdf hw.le hs]
    exact (left_int hf _).sub (left_int hf _)
  have hm (i : Fin k) : (∫ X : Fin n → ℝ, freq X s i ∂sampleLaw f n) = mass f s i := by
    simp only [freq_cdf hw.le hs]
    rw [integral_sub (left_int hf _) (left_int hf _),left_mean hf hn (mem01 hw.le hs _),
      left_mean hf hn (mem01 hw.le hs _),mass_eq hf hw.le hs]
  have he (X : Fin n → ℝ) : logScore X (average f s) =
      -∑ i, Real.log (height f s i) * freq X s i := logScore_step hw.le hs fun _ => rfl
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun i _ => (hi i).const_mul _).neg,?_⟩
  rw [integral_neg,integral_finsetSum _ fun i _ => (hi i).const_mul _,logTest_average hf hw hs]
  simp only [integral_const_mul,hm]

theorem logGain_int (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n)
    (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    Integrable (fun X => logGain f s X (T X)) (sampleLaw f n) := by
  have := hf.prob
  have h : Integrable (fun X => -∑ i, Real.log (rate X (T X) i) * freq X (T X) i)
      (sampleLaw f n) := (integrable_finsetSum _ fun i _ =>
    log_rate_int hw hn hT hm (freq_meas hw.le hT hm i) (fun X => freq_abs hw.le (hm X) X i) i).neg
  refine (log_reference hf hw hs hn).1.sub (h.congr ?_)
  filter_upwards [sample_in hf n] with X hX
  exact (logScore_mix hw (hm X) hX).symm

theorem log_gap (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n)
    (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    meanLogGap f T = (∫ X, logRisk f s X (T X) ∂sampleLaw f n) +
      ∫ X, logGain f s X (T X) ∂sampleLaw f n := by
  have := hf.prob
  have hgi := logGain_int (s := s) hf hw hs hn hT hm
  have hri := logRisk_int (s := s) hf hw hn hT hm
  obtain ⟨h1,h2⟩ := log_reference hf hw hs hn
  have he : ∀ X : Fin n → ℝ, logTest f (mix n (fitted X (T X))) -
      logScore X (mix n (fitted X (T X))) = (logRisk f s X (T X) + logGain f s X (T X)) +
        (logTest f (average f s) - logScore X (average f s)) := fun X => by
    have a := kl_step hf hw.le (hm X) (rate_pos hw (hm X) hn X) (mix_fitted hw.le (hm X) X)
    have b : kl f (average f s) = logTest f (average f s) + _ :=
      kl_step hf hw.le hs (height_pos hf hw hs) fun _ _ => rfl
    unfold logRisk logGain
    rw [a,b]
    ring
  have i2 : Integrable (fun X : Fin n → ℝ => logTest f (average f s) - logScore X (average f s))
    (sampleLaw f n) := (integrable_const _).sub h1
  have i1 : Integrable (fun X => logRisk f s X (T X) + logGain f s X (T X)) (sampleLaw f n) :=
    hri.add hgi
  unfold meanLogGap
  simp only [he]
  rw [integral_add i1 i2,integral_add hri hgi,integral_sub (integrable_const _) h1,h2,
    integral_const,probReal_univ,one_smul,sub_self,add_zero]

/-- The mean excess loss is the mean loss minus the smallest loss. -/
theorem log_risk (hf : Density f) (hw : 0 < w) (hn : 0 < n)
    (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    (∫ X, logRisk f s X (T X) ∂sampleLaw f n) = meanLogLoss f T - kl f (average f s) := by
  have := hf.prob
  have h : Integrable (fun X => kl f (mix n (fitted X (T X)))) (sampleLaw f n) :=
    ((logRisk_int (s := s) hf hw hn hT hm).add (integrable_const (kl f (average f s)))).congr
      (ae_of_all _ fun X => by simp [logRisk])
  unfold logRisk meanLogLoss
  rw [integral_sub h (integrable_const _),integral_const,probReal_univ,one_smul]

/-- **The factor four for likelihood.** Let f be a positive continuously differentiable density
and let s be the unique and well determined best cuts, for the Kullback-Leibler loss, of k ≥ 2
bins of width at least w > 0. There is a number m > 0 with the following property. Choose the
cuts by the plain likelihood of n observations, up to an error o n with n^(2/3) o n → 0, and mix
the fitted histogram with the uniform density with weight 1/n. Then the expected loss exceeds the
smallest loss by about m n^(-2/3), and the expected gap between the test and the training score
is about 4 m n^(-2/3). -/
theorem factor_four_log (hf : Density f) (hw : 0 < w) (hk : 2 ≤ k) (hb : BestLogCuts f k w s) :
    ∃ m > 0, ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * o n) atTop (𝓝 0) → (∀ n, LogFits w (o n) (T n)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (meanLogLoss f (T n) - kl f (average f s)))
        atTop (𝓝 m) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * meanLogGap f (T n)) atTop (𝓝 (4*m)) := by
  have hs := hb.mem
  obtain ⟨η,hη⟩ := exists_room hw hb
  obtain ⟨C,hC,h⟩ := limits (P := likelihood f s) hf hw hk (log_regular hf hw hb) hb
    (fun j h0 h1 => log_coef_ne hf hw hb hη h0 h1) (likelihood_scores hf hw hb)
  refine ⟨C/3,by positivity,fun o T ho hT => ?_⟩
  simp only [scale_sq] at ho ⊢
  have ho' : Tendsto (fun n : ℕ => widthScale n^2 * (o n + 2/n)) atTop (𝓝 0) := by
    have h1 := ho.add (scale_top.const_div_atTop 2)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hm : 0 < widthScale n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    rw [mul_add,← scale_cube n]
    congr 1
    field_simp
  obtain ⟨h1,h2⟩ := h _ T ho' (fun n => (hT n).mem) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : 0 < n := by omega
    refine ⟨logRisk_int hf hw hn0 (hT n).meas (hT n).mem,
      logGain_int hf hw hs hn0 (hT n).meas (hT n).mem,?_⟩
    filter_upwards [sample_in hf n] with X hX u hu
    exact mix_near hw hn (hT n) hX hu)
  constructor
  · refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact congrArg _ (log_risk hf hw hn (hT n).meas (hT n).mem)
  · have h3 := h1.add h2
    rw [show C/3+C = 4*(C/3) by ring] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [log_gap hf hw hs hn (hT n).meas (hT n).mem,mul_add]
    rfl

end OracleCount.FactorFour
