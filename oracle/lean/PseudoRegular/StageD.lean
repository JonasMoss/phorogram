module

public import PseudoRegular.RunAttain
public import PseudoRegular.RunZero
public import PseudoRegular.RunBind
public import PseudoRegular.RunParams
public import PseudoRegular.RunLower
import Mathlib.Tactic

/-! The priced and hard-cap sample limits for H¹ densities, without a width floor. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot AlmostSure

variable {f : ℝ → ℝ} {l t : ℝ} {K : ℕ → ℕ}

theorem runLower (h : H1Density f) (ht : 0 ≤ t) : RunLower f t := by
  intro ε he
  have hh := runPriced_lower ht h.dens (run_errors h.dens (local_good ht h.dens)) he
  simp only [h.law_ext, runPricedLoss_ext, runG_ext] at hh
  exact hh

theorem priced_sample_mean (h : H1Density f) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (∫ X, runPricedLoss f t X ∂sampleLaw f n) / scale n) atTop
      (𝓝 (runG f t)) :=
  runPriced_mean h ht (runLower h ht)

theorem priced_sample_l1 (h : H1Density f) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ X, |runPricedLoss f t X / scale n - runG f t| ∂sampleLaw f n)
      atTop (𝓝 0) :=
  runPriced_l1 h ht (runLower h ht)

theorem critical_excess (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l) :
    Tendsto (fun n : ℕ => ∫ X, max ((n:ℝ)^(2/3:ℝ)*runLoss f X (K n) - capG f l) 0
      ∂sampleLaw f n) atTop (𝓝 0) := by
  refine run_sure_deviation (φ := fun x => max x 0) h (measurable_id.max measurable_const)
    (fun _ => le_max_right _ _) (fun x => max_le (le_abs_self x) (abs_nonneg x)) (hk.pos hl) ?_
  intro ε he
  exact (critical_sure_upper h hl hk he).mono
    (Eventually.of_forall fun _ _ hu => max_le (by linarith) he.le)

theorem critical_mean_upper (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(2/3:ℝ) * (∫ X, runLoss f X (K n) ∂sampleLaw f n) ≤ capG f l + ε := by
  have := h.prob
  filter_upwards [hk.pos hl,eventually_gt_atTop 0,(critical_excess h hl hk).eventually_lt_const he]
    with n hK hn hu
  have hi := ((runLoss_int h hn hK).const_mul ((n:ℝ)^(2/3:ℝ))).sub (integrable_const (capG f l))
  have hb := (integral_mono hi (hi.sup (integrable_const 0)) (fun _ => le_max_left _ _)).trans hu.le
  simp only [Pi.sub_apply] at hb
  rw [integral_sub ((runLoss_int h hn hK).const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hb
  linarith

theorem critical_dual_lower (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l)
    (ht : 0 ≤ t) (low : RunLower f t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, runG f t - l*t - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, runLoss f X (K n) ∂sampleLaw f n := by
  have := h.prob
  filter_upwards [hk.pos hl,eventually_gt_atTop 0,low _ (half_pos he),
    (hk.mul_const t).eventually_lt_const (lt_add_of_pos_right _ (half_pos he))]
    with n hK hn h1 h2
  have hi := (runLoss_int h hn hK).const_mul (n:ℝ)
  have hb := integral_mono (runPricedLoss_int h ht hn) (hi.add (integrable_const (t*K n)))
    fun X => weak_duality f X hK ht
  simp only [Pi.add_apply] at hb
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at hb
  have hh := h1.trans (div_le_div_of_nonneg_right hb (scale_pos hn).le)
  rw [add_div,← scale_cube n,pow_succ,mul_right_comm,mul_div_cancel_right₀ _ (scale_pos hn).ne',
    scale_sq] at hh
  rw [div_mul_eq_mul_div,mul_comm _ t] at h2
  linarith


/-- The only lower estimate needed at ratio l is at a single dual maximizer. -/
theorem critical_l1_of_price (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l)
    (ht : 0 ≤ t) (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t)
    (low : RunLower f t) :
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ)*runLoss f X (K n) - capG f l|
      ∂sampleLaw f n) atTop (𝓝 0) := by
  have := h.prob
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/4 := by positivity
  filter_upwards [hk.pos hl,eventually_gt_atTop 0,critical_dual_lower h hl hk ht low he',
    (critical_excess h hl hk).eventually_lt_const he'] with n hK hn hlow hu
  rw [← capG_eq ht hm] at hlow
  let Y (X : Fin n → ℝ) := (n:ℝ)^(2/3:ℝ)*runLoss f X (K n) - capG f l
  have hi : Integrable Y (sampleLaw f n) :=
    ((runLoss_int h hn hK).const_mul _).sub (integrable_const _)
  have hp : Integrable (fun X => max (Y X) 0) (sampleLaw f n) :=
    hi.sup (integrable_const 0)
  have h1 : (∫ X, Y X ∂sampleLaw f n) =
      (n:ℝ)^(2/3:ℝ)*(∫ X, runLoss f X (K n) ∂sampleLaw f n) - capG f l := by
    unfold Y
    rw [integral_sub ((runLoss_int h hn hK).const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
  have h2 : (∫ X, |Y X| ∂sampleLaw f n) =
      2*(∫ X, max (Y X) 0 ∂sampleLaw f n) - ∫ X, Y X ∂sampleLaw f n := by
    rw [← integral_const_mul,← integral_sub (hp.const_mul _) hi]
    exact integral_congr_ae (ae_of_all _ fun X => by
      change |Y X| = 2 * max (Y X) 0 - Y X
      rcases le_total 0 (Y X) with h'|h'
      · rw [abs_of_nonneg h',max_eq_left h']; ring
      · rw [abs_of_nonpos h',max_eq_right h']; ring)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  change (∫ X, |Y X| ∂sampleLaw f n) < ε
  change (∫ X, max (Y X) 0 ∂sampleLaw f n) < ε/4 at hu
  linarith

/-- The scaled oracle tracks the dual value in L¹ for every positive critical ratio. -/
theorem critical_l1 (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l) :
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ)*runLoss f X (K n) - capG f l|
      ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨t,ht,hm⟩ := runG_max h hl
  exact critical_l1_of_price h hl hk ht hm (runLower h ht)

/-- The limiting expected risk with a hard run cap and unrestricted positive bin widths. -/
theorem critical_mean (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, runLoss f X (K n) ∂sampleLaw f n)
      atTop (𝓝 (capG f l)) :=
  run_mean_of_l1 h (hk.pos hl) (critical_l1 h hl hk)

end OracleCount.PseudoRegular
