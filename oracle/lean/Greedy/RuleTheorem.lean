import Greedy.RuleBound
import Greedy.RuleChoice
import SharpCount.ContentsRules

/-!
# One greedy rule for all densities in H¹[0,1]

`greedy_rule`: a histogram computed from the sample alone, with all cuts from greedy trees or at block ends, has the loss
of the best histogram to first order, for every density in H¹[0,1]. The estimate is a linear spline
chosen by cross-validation. The number of blocks is chosen from the sample too.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount GreedyStuck GreedyBlock
open OracleCount.GeneralPilot
open OracleCount.SharpRisk (sharpC)
open scoped Interval Topology
noncomputable section
namespace GreedyRule

/-- A measurable rule exists, for every measurable estimate. -/
theorem exists_fit {n : ℕ} (hn : 0 < n) {g : (Fin n → ℝ) → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    ∃ (M : (Fin n → ℝ) → ℕ) (H : (Fin n → ℝ) → ℝ → ℝ), Measurable M ∧ Measurable (Function.uncurry H) ∧
      ∀ X, IsGreedyFit (g X) X (M X) (H X) := by
  obtain ⟨step, s1, s2, s3⟩ := exists_step n
  have hs : IsStep step := ⟨s1, s2, s3⟩
  obtain ⟨M, H, hM, hH, h⟩ := exists_choice hn hg hs (starts n) (A := fun m i X => (fitBase (g X) m i, fitSlope (g X) m i))
    fun m i => fit_meas hg m i
  refine ⟨M, H, hM, hH, fun X => ?_⟩
  obtain ⟨h1, cs, h2, h3, h4, h5⟩ := h X
  exact ⟨fun m i _ => stepRule step X (fitBase (g X) m i, fitSlope (g X) m i), fun m i _ j _ => stepRule_greedy hs, h1,
    cs, h2, h3, h4, h5⟩

theorem sqDist_meas {n : ℕ} {f : ℝ → ℝ} (h : H1Density f) {H : (Fin n → ℝ) → ℝ → ℝ} (hH : Measurable (Function.uncurry H)) :
    Measurable fun X => sqDist (H X) f := by
  simp only [sqDist_unit]
  have h2 : Measurable (Function.uncurry fun X x => (H X x - ext f x)^2) :=
    (hH.sub (h.dens.cont.measurable.comp measurable_snd)).pow_const 2
  have := unitVol_isProb
  exact h2.stronglyMeasurable.integral_prod_right.measurable

/-- What the rule reaches for the density f: the loss of the best histogram to first order, blocks that are wide against
n^(-1/3), and a number of starts that tends to infinity in probability. -/
structure Reaches (f : ℝ → ℝ) (M : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (H : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop where
  int : ∀ᶠ n in atTop, Integrable (fun X => ∫ x in (0:ℝ)..1, (H n X x - f x)^2) (sampleLaw f n)
  excess : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, ((∫ x in (0:ℝ)..1, (H n X x - f x)^2) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0)
  risk : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x in (0:ℝ)..1, (H n X x - f x)^2) ∂sampleLaw f n) atTop
    (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ)))
  blocks : Tendsto (fun n : ℕ => (∫ X, (M n X:ℝ) ∂sampleLaw f n)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)
  starts : ∀ k : ℕ, Tendsto (fun n : ℕ => (sampleLaw f n).real {X | startNo n (M n X) ≤ k}) atTop (𝓝 0)

/-- **Every accurate estimate will do.** -/
theorem reaches {f : ℝ → ℝ} (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : PilotRisk f g)
    (hc : ∀ n X, Continuous (g n X)) {M : ∀ n : ℕ, (Fin n → ℝ) → ℕ} {H : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hM : ∀ n, Measurable (M n)) (hH : ∀ n, Measurable (Function.uncurry (H n)))
    (hfit : ∀ n, 0 < n → ∀ X, IsGreedyFit (g n X) X (M n X) (H n X)) : Reaches f M H := by
  have hprob := h.prob
  have hoi : ∀ n : ℕ, 0 < n → Integrable (oracleLoss f) (sampleLaw f n) := fun n hn => by
    have := SharpRisk.ext_integrable h n hn
    rwa [h.law_ext, funext (oracleLoss_ext (n := n) f)] at this
  have hMi : ∀ n : ℕ, 0 < n → Integrable (fun X => (M n X:ℝ)) (sampleLaw f n) := fun n hn => by
    refine Integrable.of_bound (C := n) (measurable_from_top.comp (hM n)).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    obtain ⟨-, -, h1, -⟩ := hfit n hn X
    exact_mod_cast h1.2
  -- integrability of the loss
  have hint : ∀ᶠ n in atTop, Integrable (fun X => sqDist (H n X) f) (sampleLaw f n) := by
    filter_upwards [fit_bound h hg hc one_pos, eventually_gt_atTop 0] with n hU hn
    obtain ⟨U, u1, -, u3⟩ := hU
    refine u1.mono' (sqDist_meas h (hH n)).aestronglyMeasurable ?_
    filter_upwards [u3] with X hX
    rw [Real.norm_of_nonneg (sqDist_nonneg _ _)]
    have := (hX _ _ (hfit n hn X)).2
    have h0 : (0:ℝ) ≤ (M n X:ℝ)/n := by positivity
    linarith
  -- both quantities at once
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      0 ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, (sqDist (H n X) f - oracleLoss f X) ∂sampleLaw f n ∧
      (n:ℝ)^(2/3:ℝ) * (∫ X, (sqDist (H n X) f - oracleLoss f X) ∂sampleLaw f n) +
        (∫ X, (M n X:ℝ) ∂sampleLaw f n)/(n:ℝ)^(1/3:ℝ) ≤ ε := by
    intro ε hε
    filter_upwards [fit_bound h hg hc hε, hint, eventually_gt_atTop 0] with n hU hi hn
    obtain ⟨U, u1, u2, u3⟩ := hU
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hi2 : Integrable (fun X => sqDist (H n X) f - oracleLoss f X) (sampleLaw f n) := hi.sub (hoi n hn)
    constructor
    · refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
      filter_upwards [u3] with X hX
      exact sub_nonneg.mpr (hX _ _ (hfit n hn X)).1
    · refine le_trans ?_ u2
      · have e : (∫ X, (M n X:ℝ) ∂sampleLaw f n)/(n:ℝ)^(1/3:ℝ) = (n:ℝ)^(2/3:ℝ) * ∫ X, (M n X:ℝ)/n ∂sampleLaw f n := by
          have e23 : (n:ℝ)^(2/3:ℝ) = n/(n:ℝ)^(1/3:ℝ) := by
            have := SharpRisk.scaled_eq hn 1; simpa using this
          rw [integral_div, e23]; field_simp
        rw [e, ← mul_add, ← integral_add hi2 ((hMi n hn).div_const _)]
        refine mul_le_mul_of_nonneg_left (integral_mono_ae (hi2.add ((hMi n hn).div_const _)) (u1.sub (hoi n hn)) ?_) (by positivity)
        filter_upwards [u3] with X hX
        have := (hX _ _ (hfit n hn X)).2
        change sqDist (H n X) f - oracleLoss f X + (M n X:ℝ)/n ≤ U X - oracleLoss f X
        linarith
  have hM0 : ∀ n : ℕ, 0 ≤ (∫ X, (M n X:ℝ) ∂sampleLaw f n)/(n:ℝ)^(1/3:ℝ) := fun n =>
    div_nonneg (integral_nonneg fun X => Nat.cast_nonneg _) (by positivity)
  have hex : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (sqDist (H n X) f - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hn.1]
    linarith [hn.2, hM0 n]
  have hbl : Tendsto (fun n : ℕ => (∫ X, (M n X:ℝ) ∂sampleLaw f n)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM0 n)]
    linarith [hn.2, hn.1]
  refine ⟨hint, hex, ?_, hbl, fun k => ?_⟩
  · have h1 := hex.add (SharpRisk.oracle_tendsto h)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hint, eventually_gt_atTop 0] with n hi hn
    rw [integral_sub hi (hoi n hn), mul_sub, sub_add_cancel]; rfl
  · have h1 := hbl.const_mul ((k:ℝ)^2+1)
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    set T := (n:ℝ)^(1/3:ℝ) with hT
    have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
    have h2 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun X => Nat.cast_nonneg (M n X)) (hMi n hn) (T/((k:ℝ)^2+1))
    have h3 : (sampleLaw f n).real {X | startNo n (M n X) ≤ k} ≤ (sampleLaw f n).real {X | T/((k:ℝ)^2+1) ≤ (M n X:ℝ)} := by
      refine measureReal_mono fun X hX => ?_
      obtain ⟨-, -, h4, -⟩ := hfit n hn X
      have h5 : (0:ℝ) < M n X := by exact_mod_cast h4.1
      have h6 : √(T/M n X) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hX)
      rw [Real.sqrt_le_left (Nat.cast_nonneg k), div_le_iff₀ h5] at h6
      change T/((k:ℝ)^2+1) ≤ (M n X:ℝ)
      rw [div_le_iff₀ (by positivity)]; linarith
    refine h3.trans ?_
    have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((k:ℝ)^2+1)/T)
    rw [← mul_assoc, show ((k:ℝ)^2+1)/T*(T/((k:ℝ)^2+1)) = 1 by field_simp, one_mul] at h7
    refine h7.trans_eq ?_
    ring

/-- The choice s of the number of cells minimizes the cross-validation score, and is measurable. -/
structure CrossValidated (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) : Prop where
  meas : ∀ n j, MeasurableSet {X | s n X = j}
  least : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X

/-- **One greedy rule for all densities.** There is one histogram H n X with M n X blocks for each sample X of size n. It is measurable, and it
is computed from the sample alone, as `IsGreedyFit` says, with the cross-validated linear spline as the estimate.
For every density in H¹[0,1] its loss is that of the best histogram for the same sample, up to o(n^(-2/3)) in mean. -/
theorem greedy_rule : ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) (M : ∀ n : ℕ, (Fin n → ℝ) → ℕ)
    (H : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ), CrossValidated s ∧ (∀ n, Measurable (M n)) ∧ (∀ n, Measurable (Function.uncurry (H n))) ∧
      (∀ n, 0 < n → ∀ X, IsGreedyFit (cvSpline n (s n) X) X (M n X) (H n X)) ∧
      ∀ f : ℝ → ℝ, H1Density f → Reaches f M H := by
  classical
  obtain ⟨s, B, hR, -⟩ := SharpCount.exists_fittedRule
  have hcv : CrossValidated s := ⟨hR.index, hR.score⟩
  have hmeas : ∀ n, Measurable (Function.uncurry (cvSpline n (s n))) := fun n => by
    simp only [Function.uncurry_def, cvSpline, nodal, hatSum]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((cvSpline_coef (hcv.meas n) _).comp measurable_fst).mul ((hat_cont _ _).measurable.comp measurable_snd)
  have hex : ∀ n, ∃ (M : (Fin n → ℝ) → ℕ) (H : (Fin n → ℝ) → ℝ → ℝ), Measurable M ∧ Measurable (Function.uncurry H) ∧
      (0 < n → ∀ X, IsGreedyFit (cvSpline n (s n) X) X (M X) (H X)) := fun n => by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · exact ⟨0, 0, measurable_const, measurable_const, fun h => absurd h (by omega)⟩
    · obtain ⟨M, H, h1, h2, h3⟩ := exists_fit hn (hmeas n)
      exact ⟨M, H, h1, h2, fun _ => h3⟩
  choose M H h1 h2 h3 using hex
  exact ⟨s, M, H, hcv, h1, h2, h3, fun f h => reaches h (cvSpline_risk h hcv.meas hcv.least) (fun _ _ => hatSum_cont _ _) h1 h2 h3⟩

end GreedyRule
