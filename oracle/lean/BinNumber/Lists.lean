import BinNumber.Cuts
import ClassRule.Basic
import LinearTime.Choice

/-! # One spline score for any list of fitted histograms

For each n there is a list of histograms whose cuts are measurable functions of the sample. The
rule takes the histogram closest to the cross-validated spline of the same sample. Its mean loss
divided by the mean of the least loss in the list tends to one. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.BinNumber
open GeneralPilot SharpRisk ClassRule HaarRisk
open Information (J J_pos)

variable {f : ℝ → ℝ} {n : ℕ} {ι : Type} {k : ι → ℕ}

/-- The loss of histogram i of the list, for the sample X. -/
def listLoss (f : ℝ → ℝ) (c : ∀ i, (Fin n → ℝ) → Fin (k i + 1) → ℝ) (i : ι) (X : Fin n → ℝ) : ℝ :=
  histLoss f X (cutBins (c i X))

/-- Hindsight: the least true loss in the list, for the sample X. -/
def hindsight (f : ℝ → ℝ) (c : ∀ i, (Fin n → ℝ) → Fin (k i + 1) → ℝ) (X : Fin n → ℝ) : ℝ :=
  ⨅ i, listLoss f c i X

/-- The choice R takes, for every sample, the histogram of the list that is closest to the
cross-validated linear spline of that sample. It is a measurable function of the sample. -/
structure ClosestToSpline (c : ∀ i, (Fin n → ℝ) → Fin (k i + 1) → ℝ) (R : (Fin n → ℝ) → ι) :
    Prop where
  meas : ∀ i, MeasurableSet {X | R X = i}
  closest : ∀ X i, listLoss (LinearTime.pilot n X) c (R X) X ≤ listLoss (LinearTime.pilot n X) c i X

/-- At every sample size: the root risk of the rule exceeds that of hindsight by at most twice
the root risk of the spline, for every list. -/
theorem list_risk [Countable ι] [Nonempty ι] (h : H1Density f)
    (hi : Integrable (fun X => sqDist (LinearTime.pilot n X) f) (sampleLaw f n))
    {c : ∀ i, (Fin n → ℝ) → Fin (k i + 1) → ℝ} (hc : ∀ i, Measurable (c i))
    (hC : ∀ i X, Cuts (c i X)) (ho : Integrable (hindsight f c) (sampleLaw f n))
    {R : (Fin n → ℝ) → ι} (hR : ClosestToSpline c R) :
    Integrable (fun X => listLoss f c (R X) X) (sampleLaw f n) ∧
      ∫ X, hindsight f c X ∂sampleLaw f n ≤ ∫ X, listLoss f c (R X) X ∂sampleLaw f n ∧
      √(∫ X, listLoss f c (R X) X ∂sampleLaw f n) ≤ √(∫ X, hindsight f c X ∂sampleLaw f n) +
        2 * √(∫ X, pilotErr (LinearTime.pilot n X) f 0 ∂sampleLaw f n) := by
  have hl (i) : Measurable (listLoss f c i) := loss_meas_fixed (h1_cont h) (hc i) (hC i)
  have ho' : Measurable (hindsight f c) := Measurable.iInf hl
  have hg := (LinearTime.risk h).l2 n
  have hm : Measurable fun X => listLoss f c (R X) X := by
    intro s hs
    have e : (fun X => listLoss f c (R X) X) ⁻¹' s =
        ⋃ i, {X | R X = i} ∩ listLoss f c i ⁻¹' s := by ext X; simp
    rw [e]
    exact MeasurableSet.iUnion fun i => (hR.meas i).inter (hl i hs)
  have h0 (X i) : 0 ≤ listLoss f c i X := histLoss_nonneg _ _ _
  have hle (X) : hindsight f c X ≤ listLoss f c (R X) X :=
    ciInf_le ⟨0, forall_mem_range.mpr (h0 X)⟩ _
  have hd (X) : √(listLoss f c (R X) X) ≤
      √(hindsight f c X) + 2 * √(pilotErr (LinearTime.pilot n X) f 0) :=
    Near.attain (P := fun i => cutBins (c i X)) (τ := 0)
      (fun j => by rw [add_zero]; exact hR.closest X j) le_rfl (h1_memLp h) (hg.memLp X)
  have hp (X) := pilotErr_nonneg (LinearTime.pilot n X) f le_rfl
  have hq (X) : (√(listLoss f c (R X) X) - √(hindsight f c X))^2 ≤
      4 * pilotErr (LinearTime.pilot n X) f 0 := by
    nlinarith [hd X, Real.sqrt_le_sqrt (hle X), Real.sq_sqrt (hp X),
      Real.sqrt_nonneg (pilotErr (LinearTime.pilot n X) f 0)]
  have hpi : Integrable (fun X => pilotErr (LinearTime.pilot n X) f 0) (sampleLaw f n) := by
    simpa [pilotErr] using hi.const_mul 2
  have he : Integrable (fun X => (√(listLoss f c (R X) X) - √(hindsight f c X))^2)
      (sampleLaw f n) :=
    (hpi.const_mul 4).mono' ((hm.sqrt.sub ho'.sqrt).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hq X)
  obtain ⟨h1, h2⟩ := root_mean hm ho' (fun X => h0 X _) (fun X => Real.iInf_nonneg (h0 X)) ho he
  refine ⟨h1, integral_mono ho h1 hle, ?_⟩
  have h3 := Real.sqrt_le_sqrt (integral_mono he (hpi.const_mul 4) hq)
  rw [integral_const_mul, Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num,
    Real.sqrt_sq zero_le_two] at h3
  linarith [(abs_le.mp h2).2]

/-- If √b ≤ √a + e with e → 0 and a stays away from 0, then b/a → 1. -/
theorem ratio_of_root {a b e : ℕ → ℝ} {l : ℝ} (hl : 0 < l) (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, l ≤ a n) (h : ∀ᶠ n in atTop, a n ≤ b n ∧ √(b n) ≤ √(a n) + e n) :
    Tendsto (fun n => b n / a n) atTop (𝓝 1) := by
  have hu : Tendsto (fun n => (1 + |e n|/√l)^2) atTop (𝓝 1) := by
    simpa using ((he.abs.div_const (√l)).const_add 1).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [ha, h] with n h1 h2 using (one_le_div (hl.trans_le h1)).mpr h2.1
  · filter_upwards [ha, h] with n h1 h2
    have h0 := hl.trans_le h1
    have hc := Real.sqrt_pos.mpr hl
    have h4 : |e n| ≤ √(a n) * (|e n|/√l) := by
      rw [mul_div_assoc', le_div_iff₀ hc, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (abs_nonneg _)
    have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (show √(b n) ≤ √(a n) * (1 + |e n|/√l) by linarith [h2.2, le_abs_self (e n)]) 2
    rwa [mul_pow, Real.sq_sqrt h0.le, Real.sq_sqrt (h0.le.trans h2.1), ← div_le_iff₀' h0] at h5

/-- **One spline score matches hindsight for every list of fitted histograms.** The lists may
change with n in any way, may be infinite but countable, and their cuts may depend on the sample. -/
theorem list_attains (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {ι : ℕ → Type} [∀ n, Countable (ι n)] [∀ n, Nonempty (ι n)] {k : ∀ n, ι n → ℕ}
    {c : ∀ n, ∀ i, (Fin n → ℝ) → Fin (k n i + 1) → ℝ} (hc : ∀ n i, Measurable (c n i))
    (hC : ∀ n i X, Cuts (c n i X))
    (ho : ∀ᶠ n in atTop, Integrable (hindsight f (c n)) (sampleLaw f n))
    {R : ∀ n, (Fin n → ℝ) → ι n} (hR : ∀ n, ClosestToSpline (c n) (R n)) :
    (∀ᶠ n in atTop, Integrable (fun X => listLoss f (c n) (R n X) X) (sampleLaw f n)) ∧
    Tendsto (fun n => (∫ X, listLoss f (c n) (R n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  have hg := LinearTime.risk h
  have H : ∀ᶠ n in atTop, _ := (hg.int.and ho).mono fun n hn =>
    list_risk h hn.1 (hc n) (hC n) hn.2 (hR n)
  refine ⟨H.mono fun n hn => hn.1, ?_⟩
  obtain ⟨-, hl⟩ := pilotErr_lim h hg (τ := fun _ => 0) (by simp)
  have he : Tendsto (fun n : ℕ => 2 * √((n:ℝ)^(2/3:ℝ) *
      ∫ X, pilotErr (LinearTime.pilot n X) f 0 ∂sampleLaw f n)) atTop (𝓝 0) := by
    simpa using hl.sqrt.const_mul 2
  have hL : 0 < sharpC * J f := mul_pos sharpC_pos (J_pos h hne)
  refine (ratio_of_root (half_pos hL) he
    (a := fun n => (n:ℝ)^(2/3:ℝ) * ∫ X, hindsight f (c n) X ∂sampleLaw f n)
    (b := fun n => (n:ℝ)^(2/3:ℝ) * ∫ X, listLoss f (c n) (R n X) X ∂sampleLaw f n) ?_ ?_).congr' ?_
  · filter_upwards [(oracle_tendsto h).eventually (lt_mem_nhds (half_lt_self hL)),
      eventually_gt_atTop 0, ho] with n h1 hn h2
    refine h1.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integral_mono ((oracle_risk h).choose_spec.2 n hn).1 h2
      fun X => le_ciInf fun i => oracleLoss_le f X (hC n i X).free
  · filter_upwards [H] with n hn
    have hs : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by positivity
    refine ⟨mul_le_mul_of_nonneg_left hn.2.1 hs, ?_⟩
    simp only [Real.sqrt_mul hs]
    linarith [mul_le_mul_of_nonneg_left hn.2.2 (Real.sqrt_nonneg ((n:ℝ)^(2/3:ℝ)))]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_mul_left _ _ (by positivity)

end OracleCount.BinNumber
