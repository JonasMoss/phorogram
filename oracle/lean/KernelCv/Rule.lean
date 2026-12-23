module

public import KernelCv.Line
public import LineRisk.Knots
public import GeneralPilot.Spline

/-! # One histogram rule with the sharp risk for every density in H¹(ℝ)

`line_cv_rule`: fit the histogram to the cross-validated kernel estimate, all from the same sample.
The rule does not depend on f, and n^{2/3} times its risk tends to `lineLimit f` for every density
in H¹(ℝ). `pilot_rule` is the step from any pilot, `line_cv_fits` a bound for all fits at once. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv
open GeneralPilot LineRisk

variable {k f : ℝ → ℝ}

theorem lineFine_univ (K : ℝ) {w : ℝ} (hw : 0 ≤ w) : LineFine univ 0 K w :=
  ⟨fun z _ _ => ⟨z, mem_univ _, by simp⟩, fun z => ⟨z, mem_univ _, by simpa using hw⟩⟩

theorem lineNear_knots {n : ℕ} {g : ℝ → ℝ} {X : Fin n → ℝ} {τ : ℝ} {B : Bins}
    (h : LineNear g X τ B) : LineKnotFit g X univ τ B :=
  ⟨h.1, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun C hC _ => h.2 C hC⟩

/-- One error, small in mean, bounds the excess loss of every fit to an accurate pilot. -/
theorem pilot_fits (h : LineH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : LinePilotRisk f g)
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ B, LineNear (g n X) X (τ n) B →
        lineLoss f X B ≤ lineOracle f X + R n X := by
  obtain ⟨R, h0, h1, h2, h3⟩ := line_any_knots h hg one_pos (d := fun _ => 0)
    (K := fun n => n) (fun _ => le_rfl) hτ0 tendsto_natCast_atTop_atTop (by simp) hτ
  refine ⟨R, h0, h1, h2, h3.mono fun n h4 => h4.mono fun X h5 B hB => ?_⟩
  exact h5 univ B (lineFine_univ _ (by positivity)) (lineNear_knots hB)

/-- **From a pilot to a histogram.** Every measurable fit to a pilot with risk o(n^{-2/3}) has the
sharp risk, and its mean excess over the oracle is o(n^{-2/3}). -/
theorem pilot_rule (h : LineH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : LinePilotRisk f g)
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hB : ∀ n X, LineNear (g n X) X (τ n) (B n X))
    (hm : ∀ n, Measurable fun X => lineLoss f X (B n X)) :
    (∀ᶠ n in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
      atTop (𝓝 (lineLimit f)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (lineLoss f X (B n X) - lineOracle f X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) := by
  obtain ⟨R, _, h1, h2, h3⟩ := pilot_fits h hg hτ0 hτ
  obtain ⟨-, -, hO, hlim⟩ := line_sharp_risk h
  have hi : ∀ᶠ n in atTop,
      Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) := by
    filter_upwards [h1, h3, eventually_ge_atTop 1] with n h4 h5 hn
    refine ((hO n hn).add h4).mono' (hm n).aestronglyMeasurable ?_
    filter_upwards [h5] with X hX
    rw [Real.norm_of_nonneg (lineLoss_nonneg _ _ _)]
    exact hX _ (hB n X)
  have he : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (lineLoss f X (B n X) - lineOracle f X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (integral_nonneg fun X => sub_nonneg.mpr (lineOracle_le f (hB n X).1))) ?_ h2
    filter_upwards [h1, h3, hi, eventually_ge_atTop 1] with n h4 h5 h6 hn
    refine mul_le_mul_of_nonneg_left (integral_mono_ae (h6.sub (hO n hn)) h4 ?_) (by positivity)
    filter_upwards [h5] with X hX
    exact sub_le_iff_le_add'.mpr (hX _ (hB n X))
  refine ⟨hi, ?_, he⟩
  have h7 := hlim.add he
  rw [add_zero] at h7
  refine h7.congr' ?_
  filter_upwards [hi, eventually_ge_atTop 1] with n h4 hn
  rw [integral_sub h4 (hO n hn)]; ring

/-- The bound for all fits to the cross-validated estimate at once. -/
theorem line_cv_fits (hk : SymKernel k) (h : LineH1 f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)} (hs : ∀ n, CvSelect volume (scaled k) n (s n))
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ B,
        LineNear (cvPilot (scaled k) n (s n) X) X (τ n) B →
          lineLoss f X B ≤ lineOracle f X + R n X :=
  pilot_fits h (line_cv_pilot hk h hs) hτ0 hτ

/-! ### Measurability of the selected estimate -/

/-- For each interval the integral of the selected estimate is a random variable, and so is the
integral of its square. -/
theorem cvPilot_int_meas {μ : Measure ℝ} [SFinite μ] {K : ℝ → ℝ → ℝ → ℝ}
    (hK : ∀ b, Measurable (Function.uncurry (K b))) {n : ℕ}
    {s : (Fin n → ℝ) → Fin (levels n)} (hs : ∀ j, MeasurableSet {X | s X = j}) :
    (Measurable fun X => ∫ x, cvPilot K n s X x ∂μ) ∧
      Measurable fun X => ∫ x, cvPilot K n s X x ^ 2 ∂μ := by
  constructor
  · exact measurable_select hs (φ := fun j X => ∫ x, linPilot (K (width j)) X x ∂μ) fun j =>
      ((linPilot_meas (hK (width j))).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  · exact measurable_select hs (φ := fun j X => ∫ x, linPilot (K (width j)) X x ^ 2 ∂μ) fun j =>
      (((linPilot_meas (hK (width j))).pow_const 2).stronglyMeasurable.integral_prod_right'
        (ν := μ)).measurable

/-- **(B) One rule for every density in H¹(ℝ).** Let k be a symmetric kernel and τ n > 0 with
n^{2/3} τ n → 0. There are widths s n and histograms B n, functions of the sample only, such that
s n minimizes the cross-validation score and B n is within τ n of the best fit to the estimate with
that width. For every density in H¹(ℝ), n^{2/3} times the risk of B n tends to `lineLimit f`, and
the mean excess over the oracle is o(n^{-2/3}). No moment, tail or extra smoothness condition. -/
theorem line_cv_rule (hk : SymKernel k) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, CvSelect volume (scaled k) n (s n)) ∧
      (∀ n X, LineNear (cvPilot (scaled k) n (s n) X) X (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, LineH1 f →
        (∀ n, Measurable fun X => lineLoss f X (B n X)) ∧
        (∀ᶠ n in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
          atTop (𝓝 (lineLimit f)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, (lineLoss f X (B n X) - lineOracle f X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) := by
  choose s hs using exists_cvSelect volume (K := scaled k) (scaled_joint hk)
  have hI (n : ℕ) (X : Fin n → ℝ) : Integrable (cvPilot (scaled k) n (s n) X) :=
    (integrable_finsetSum _ fun i _ => scaled_integrable hk (width_pos _) (X i)).div_const _
  choose B hB hm using fun n => exists_measurable_fit (g := cvPilot (scaled k) n (s n)) (hI n)
    (fun X => (linPilot_memLp (scaled_memLp hk (width_pos _)) X).integrable_sq)
    (cvPilot_int_meas (scaled_joint hk) (hs n).meas).2
    (fun l r => (cvPilot_int_meas (μ := volume.restrict (Ico l r)) (scaled_joint hk)
      (hs n).meas).1) (hτ0 n)
  refine ⟨s, B, hs, hB, fun f h => ?_⟩
  have hm' (n : ℕ) := hm n f h.density.integrable h.density.sq
  exact ⟨hm', pilot_rule h (line_cv_pilot hk h hs) (fun n => (hτ0 n).le) hτ hB hm'⟩

end OracleCount.KernelCv
