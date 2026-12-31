module

public import StringLine.Noise
public import StringLine.Crude
public import StringLine.Embed
public import LineRisk.Embed

/-! # Samples from a density on the line

The distribution function maps a sample from f to a uniform sample (`unit_law`). `sample_env`: the
walls of the string and the noise of `Noise.lean` satisfy the conditions of `Env` for almost every
sample, and the noise has small means. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B c ε h x y z : ℝ}

/-- The law of n observations with density f on the line. -/
abbrev lineSample (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) := OracleCount.sampleLaw n (tailLaw f)

theorem ext_one : ext one = one := rfl

theorem unit_cdf_law (hf : SquareDensity f) : (tailLaw f).map (lineCDF f) = densLaw one := by
  have hD := one_h1.dens
  rw [ext_one] at hD
  exact law_of_prim hf hD (lineCDF_cont hf).measurable (lineCDF_mem hf) fun x => prim_unit _

/-- The distribution function at each observation. -/
def times (f : ℝ → ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ := lineCDF f (X i)

/-- **The times are a uniform sample.** -/
theorem unit_law (hf : SquareDensity f) (n : ℕ) :
    (lineSample f n).map (times f) = GeneralPilot.sampleLaw one n := by
  have hD := one_h1.dens
  rw [ext_one] at hD
  exact transport_sample hf (lineCDF_cont hf).measurable (unit_cdf_law hf) hD n

theorem times_measurable (hf : SquareDensity f) (n : ℕ) : Measurable (times (n := n) f) :=
  Measurable.of_eval fun i => (lineCDF_cont hf).measurable.comp (measurable_pi_apply i)

theorem line_prob (hf : SquareDensity f) (n : ℕ) : IsProbabilityMeasure (lineSample f n) := by
  have := hf.prob; infer_instance

theorem line_inj (hf : SquareDensity f) (n : ℕ) :
    ∀ᵐ X ∂lineSample f n, Function.Injective X := by
  have := hf.prob
  have : NullSingletonClass (tailLaw f) := by unfold tailLaw; infer_instance
  exact pi_ae_injective n

/-- An observation is almost never at a given point. -/
theorem unit_ne (n : ℕ) (a : ℝ) : ∀ᵐ V : Fin n → ℝ ∂GeneralPilot.sampleLaw one n, ∀ i, V i ≠ a := by
  have := one_h1.prob
  rw [ae_all_iff]
  intro i
  have h1 : (densLaw one) {a} = 0 :=
    ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous)
      (measure_singleton a)
  have h2 := (measurePreserving_eval (fun _ : Fin n => densLaw one) i).measure_preimage
    (measurableSet_singleton a).nullMeasurableSet
  rw [ae_iff]
  simp only [not_not]
  refine Eq.trans ?_ (h2.trans h1)
  rfl

/-! ### The walls against the distribution function -/

theorem line_above (hf : SquareDensity f) (X : Fin n → ℝ) (y z : ℝ) :
    upCdf X z - loCdf X y ≤ lineCDF f z - lineCDF f y +
      gapErr one (times f X) (lineCDF f y) (lineCDF f z) := by
  have h1 : upCdf X z ≤ upCdf (times f X) (lineCDF f z) := by
    unfold upCdf
    gcongr with i
    split_ifs with h2 h3 <;> norm_num
    exact h3 (lineCDF_mono hf h2)
  have h2 : loCdf (times f X) (lineCDF f y) ≤ loCdf X y := by
    unfold loCdf
    gcongr with i
    split_ifs with h2 h3 <;> norm_num
    exact h3 ((lineCDF_mono hf).reflect_lt h2)
  have h3 := (abs_le.mp (closed_le_gapErr (f := one) (X := times f X) (y := lineCDF f y)
    (z := lineCDF f z))).2
  rw [prim_unit, prim_unit] at h3
  linarith

theorem line_below (hf : SquareDensity f) (X : Fin n → ℝ) (y z : ℝ) :
    lineCDF f z - lineCDF f y - gapErr one (times f X) (lineCDF f y) (lineCDF f z) ≤
      loCdf X z - upCdf X y := by
  have h1 : upCdf X y ≤ upCdf (times f X) (lineCDF f y) := by
    unfold upCdf
    gcongr with i
    split_ifs with h2 h3 <;> norm_num
    exact h3 (lineCDF_mono hf h2)
  have h2 : loCdf (times f X) (lineCDF f z) ≤ loCdf X z := by
    unfold loCdf
    gcongr with i
    split_ifs with h2 h3 <;> norm_num
    exact h3 ((lineCDF_mono hf).reflect_lt h2)
  have h3 := (abs_le.mp (open_le_gapErr (f := one) (X := times f X) (y := lineCDF f y)
    (z := lineCDF f z))).1
  rw [prim_unit, prim_unit] at h3
  linarith

/-! ### The clocks -/

theorem lineCDF_lip (hf : SquareDensity f) (hB : ∀ x, f x ≤ B) (hxy : x ≤ y) :
    lineCDF f y - lineCDF f x ≤ B*(y-x) := by
  rw [lineCDF_sub hf]
  have := intervalIntegral.integral_mono_on (μ := volume) hxy hf.integrable.intervalIntegrable
    (intervalIntegrable_const (c := B)) fun t _ => hB t
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- The clock of the whole line. -/
theorem clock_all (hf : SquareDensity f) (hB0 : 0 < B) (hB : ∀ x, f x ≤ B) :
    Clock (lineCDF f) B 1 :=
  ⟨lineCDF_mono hf, lineCDF_mem hf, hB0, fun _ _ h => lineCDF_lip hf hB h,
    fun x y => by linarith [(lineCDF_mem hf y).2, (lineCDF_mem hf x).1]⟩

/-- The clock of the part to the right of c. -/
theorem clock_right (hf : SquareDensity f) (hB0 : 0 < B) (hB : ∀ x, f x ≤ B) (c : ℝ) :
    Clock (fun x => lineCDF f (max c x)) B (1 - lineCDF f c) := by
  refine ⟨fun x y h => lineCDF_mono hf (by gcongr), fun x => lineCDF_mem hf _, hB0, fun x y h => ?_,
    fun x y => ?_⟩
  · refine (lineCDF_lip hf hB (by gcongr : max c x ≤ max c y)).trans ?_
    have : max c y - max c x ≤ y-x := by
      rcases le_total c x with h1 | h1
      · rw [max_eq_right h1, max_eq_right (h1.trans h)]
      · rw [max_eq_left h1]
        rcases le_total c y with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith
    gcongr
  · have := lineCDF_mono hf (le_max_left c x)
    linarith [(lineCDF_mem hf (max c y)).2]

/-! ### The noise -/

/-- The noise R(x) of the windows with a large error. -/
def nearR (ε : ℝ) (G : ℝ → ℝ) (V : Fin n → ℝ) (x : ℝ) : ℝ := √(rho (near ε) G V x).toReal
/-- The noise Q(x) of the windows of length at least h. -/
def farQ (h : ℝ) (G : ℝ → ℝ) (V : Fin n → ℝ) (x : ℝ) : ℝ := √(rho (far h) G V x).toReal
/-- The points at which the noise is finite. -/
def fine (ε h : ℝ) (G : ℝ → ℝ) (V : Fin n → ℝ) : Set ℝ :=
  {x | rho (near ε) G V x ≠ ⊤ ∧ rho (far h) G V x ≠ ⊤}

theorem root_sq_le (r : ℝ≥0∞) : ENNReal.ofReal (√r.toReal^2) ≤ r := by
  rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le

theorem le_root {r : ℝ≥0∞} (hr : r ≠ ⊤) {a b : ℝ} (hb : 0 < b) (h : ENNReal.ofReal ((a/b)^2) ≤ r) :
    a ≤ √r.toReal*b := by
  rw [← div_le_iff₀ hb]
  exact Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_iff_le_toReal hr).mp h)

/-- **The conditions of `Env` hold for a clean sample.** On J the clock G is the distribution
function. -/
theorem sample_env (hf : SquareDensity f) {G : ℝ → ℝ} {q : ℝ} (hG : Clock G B q) {J : Set ℝ}
    (hJ : ∀ x ∈ J, G x = lineCDF f x) (hε : 0 < ε)
    (hX : Clean G (times f X)) : Env (upCdf X) (loCdf X) (lineCDF f)
      (fun y z => gapErr one (times f X) (G y) (G z)) ε h J (fine ε h G (times f X))
      (nearR ε G (times f X)) (farQ h G (times f X)) where
  monoL := upCdf_mono X
  low := loCdf_nonneg X
  high := upCdf_le_one X
  order := loCdf_le_upCdf X
  cross _ _ := upCdf_le_loCdf X
  pos := hε
  above y hy z hz _ := by rw [hJ y hy, hJ z hz]; exact line_above hf X y z
  below y hy z hz _ := by rw [hJ y hy, hJ z hz]; exact line_below hf X y z
  R0 _ := Real.sqrt_nonneg _
  Q0 _ := Real.sqrt_nonneg _
  near u _ r hur y hy z hz x hx hA hE := le_root hA.1 (sub_pos.mpr hur)
    (rho_dom hG hX hur hx hy hz fun _ _ _ h1 => hE.trans h1)
  far u _ r hhr hur y hy z hz x hx hA := le_root hA.2 (sub_pos.mpr hur)
    (rho_dom hG hX hur hx hy hz fun _ _ h1 _ => hhr.trans h1)

theorem clean_ae (hf : SquareDensity f) (G : ℝ → ℝ) (n : ℕ) :
    ∀ᵐ X ∂lineSample f n, Clean G (times f X) := by
  have h1 : ∀ᵐ V : Fin n → ℝ ∂GeneralPilot.sampleLaw one n, Clean G V := by
    unfold Clean
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro j
    exact unit_ne n _
  rw [← unit_law hf n] at h1
  exact ae_of_ae_map (times_measurable hf n).aemeasurable h1

/-- Means of the noise carry over to samples from f. -/
theorem noise_mean (hf : SquareDensity f) {c : ℝ → ℝ → Prop} (hc : ∀ l, MeasurableSet {D | c l D})
    (G : ℝ → ℝ) (n : ℕ) : ∫⁻ X, (∫⁻ x, rho c G (times f X) x) ∂lineSample f n =
      ∫⁻ V : Fin n → ℝ, (∫⁻ x, rho c G V x) ∂GeneralPilot.sampleLaw one n := by
  rw [← unit_law hf n, lintegral_map (rho_int_measurable hc G) (times_measurable hf n)]

theorem noise_int_measurable (hf : SquareDensity f) {c : ℝ → ℝ → Prop}
    (hc : ∀ l, MeasurableSet {D | c l D}) (G : ℝ → ℝ) (n : ℕ) :
    Measurable fun X : Fin n → ℝ => ∫⁻ x, rho c G (times f X) x :=
  (rho_int_measurable hc G).comp (times_measurable hf n)

/-- If the means are finite, the noise is finite at almost every point. -/
theorem fine_ae (hf : SquareDensity f) (G : ℝ → ℝ) (n : ℕ)
    (h1 : ∫⁻ V : Fin n → ℝ, (∫⁻ x, rho (near ε) G V x) ∂GeneralPilot.sampleLaw one n ≠ ⊤)
    (h2 : ∫⁻ V : Fin n → ℝ, (∫⁻ x, rho (far h) G V x) ∂GeneralPilot.sampleLaw one n ≠ ⊤) :
    ∀ᵐ X ∂lineSample f n, ∀ᵐ x, x ∈ fine ε h G (times f X) := by
  rw [← noise_mean hf (near_meas ε)] at h1
  rw [← noise_mean hf (far_meas h)] at h2
  filter_upwards [ae_lt_top (noise_int_measurable hf (near_meas ε) G n) h1,
    ae_lt_top (noise_int_measurable hf (far_meas h) G n) h2] with X g1 g2
  filter_upwards [ae_lt_top (rho_measurable _ _ _) g1.ne, ae_lt_top (rho_measurable _ _ _) g2.ne]
    with x g3 g4
  exact ⟨g3.ne, g4.ne⟩

/-- A density in H¹ is bounded. -/
theorem lineH1_bdd (hf : LineH1 f) : ∃ B : ℝ, 0 < B ∧ ∀ x, f x ≤ B := by
  have hc := LineRisk.lineH1_cont hf
  set η := ∫ x, deriv f x^2 with hη
  have hη0 : 0 ≤ η := integral_nonneg fun x => sq_nonneg _
  refine ⟨2+η, by linarith, fun x => ?_⟩
  -- a point of [x,x+1] with f ≤ 1
  obtain ⟨y, hy, h1⟩ : ∃ y ∈ Icc x (x+1), f y ≤ 1 := by
    by_contra! h
    have h2 : ∫ t in x..x+1, f t ≤ 1 := by
      rw [← lineCDF_sub hf.density]
      linarith [(lineCDF_mem hf.density (x+1)).2, (lineCDF_mem hf.density x).1]
    have h3 : ∫ t in x..x+1, (1:ℝ) < ∫ t in x..x+1, f t :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
        continuousOn_const hc.continuousOn (fun t ht => (h t (Ioc_subset_Icc_self ht)).le)
        ⟨x, ⟨le_rfl, by linarith⟩, h x ⟨le_rfl, by linarith⟩⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    linarith
  have h2 := LineRisk.lineH1_ftc hf x y
  have h3 : ∫ t in x..y, -deriv f t ≤ ∫ t in x..y, (1 + deriv f t^2) := by
    refine intervalIntegral.integral_mono_on hy.1 (LineRisk.lineH1_int hf _ _).neg
      (intervalIntegrable_const.add (LineRisk.lineH1_sq hf _ _)) fun t _ => ?_
    nlinarith [sq_nonneg (deriv f t + 1)]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const
    (LineRisk.lineH1_sq hf _ _), intervalIntegral.integral_const, smul_eq_mul] at h3
  have h4 : ∫ t in x..y, deriv f t^2 ≤ η := by
    rw [intervalIntegral.integral_of_le hy.1]
    exact setIntegral_le_integral hf.deriv_sq (ae_of_all _ fun t => sq_nonneg _)
  linarith [hy.2]

end OracleCount.StringLine
