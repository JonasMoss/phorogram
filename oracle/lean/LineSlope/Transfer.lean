module

public import LineSlope.Band

/-! # Change of scale

A rule that attains the constant of the oracle for every density in H¹(ℝ) also attains it after the
sample is divided by a scale 2^k that is computed from the sample (`scale_transfer`). Where k = j the
rule is the original one for the density 2^j f(2^j x), and only finitely many j matter. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk FrequencyRule
variable {f : ℝ → ℝ} {σ : ℝ} {n : ℕ} {X Y : Fin n → ℝ} {B : Bins}

/-- The bins times σ. -/
def scaleBins (σ : ℝ) (B : Bins) : Bins := open Classical in B.image fun e => (σ * e.1, σ * e.2)

/-- The sample times σ. -/
def scaleSample (σ : ℝ) (X : Fin n → ℝ) : Fin n → ℝ := fun i => σ * X i

/-- The density of the sample divided by σ. -/
def scaleDensity (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := σ * f (σ * x)

theorem mem_scaleBins {e : ℝ × ℝ} : e ∈ scaleBins σ B ↔ ∃ d ∈ B, (σ * d.1, σ * d.2) = e := by
  simp [scaleBins]

theorem scaleSample_mul (σ ρ : ℝ) (X : Fin n → ℝ) :
    scaleSample σ (scaleSample ρ X) = scaleSample (σ * ρ) X := by
  funext i; simp only [scaleSample, mul_assoc]

theorem scaleSample_one (X : Fin n → ℝ) : scaleSample 1 X = X := by
  funext i; simp only [scaleSample, one_mul]

theorem scaleBins_mul (σ ρ : ℝ) (B : Bins) : scaleBins σ (scaleBins ρ B) = scaleBins (σ * ρ) B := by
  ext e
  simp only [mem_scaleBins]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨d, hd, by simp only [mul_assoc]⟩
  · rintro ⟨d, hd, rfl⟩; exact ⟨_, ⟨d, hd, rfl⟩, by simp only [mul_assoc]⟩

theorem scaleBins_one (B : Bins) : scaleBins 1 B = B := by
  ext e; simp [mem_scaleBins]

theorem scale_mem (hσ : 0 < σ) {a b x : ℝ} : σ * x ∈ Ico (σ * a) (σ * b) ↔ x ∈ Ico a b := by
  simp only [mem_Ico, mul_le_mul_iff_right₀ hσ, mul_lt_mul_iff_right₀ hσ]

theorem scale_fit (hσ : 0 < σ) (h : LineFit X B) :
    LineFit (scaleSample σ X) (scaleBins σ B) where
  proper e he := by
    obtain ⟨d, hd, rfl⟩ := mem_scaleBins.mp he
    exact mul_lt_mul_of_pos_left (h.proper d hd) hσ
  sep e he g hg := by
    obtain ⟨d, hd, rfl⟩ := mem_scaleBins.mp he
    obtain ⟨c, hc, rfl⟩ := mem_scaleBins.mp hg
    rcases h.sep d hd c hc with rfl | h1 | h1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (mul_le_mul_of_nonneg_left h1 hσ.le))
    · exact Or.inr (Or.inr (mul_le_mul_of_nonneg_left h1 hσ.le))
  covers i := by
    obtain ⟨d, hd, hi⟩ := h.covers i
    exact ⟨_, mem_scaleBins.mpr ⟨d, hd, rfl⟩, (scale_mem hσ).mpr hi⟩

theorem scale_histogram (hσ : 0 < σ) (X : Fin n → ℝ) (B : Bins) (x : ℝ) :
    histogram (scaleSample σ X) (scaleBins σ B) (σ * x) = σ⁻¹ * histogram X B x := by
  have hinj : Function.Injective fun e : ℝ × ℝ => (σ * e.1, σ * e.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, hσ.ne', or_false] at h
    exact Prod.ext h.1 h.2
  have hh (a b : ℝ) : sampleHeight (scaleSample σ X) (σ * a) (σ * b) =
      σ⁻¹ * sampleHeight X a b := by
    have hm : sampleMass (scaleSample σ X) (σ * a) (σ * b) = sampleMass X a b := by
      simp only [sampleMass, scaleSample, mul_le_mul_iff_right₀ hσ, mul_lt_mul_iff_right₀ hσ]
    rw [sampleHeight, sampleHeight, hm, ← mul_sub, ← div_div, div_right_comm, div_eq_inv_mul _ σ]
  classical
  rw [histogram, scaleBins, Finset.sum_image (hinj.injOn), histogram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hx : x ∈ Ico e.1 e.2
  · rw [indicator_of_mem ((scale_mem hσ).mpr hx), indicator_of_mem hx, hh]
  · rw [indicator_of_notMem (fun h => hx ((scale_mem hσ).mp h)), indicator_of_notMem hx, mul_zero]

theorem scale_loss (hσ : 0 < σ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) :
    lineLoss f (scaleSample σ X) (scaleBins σ B) = σ⁻¹ * lineLoss (scaleDensity σ f) X B := by
  have h1 := Measure.integral_comp_mul_left
    (fun x => (histogram (scaleSample σ X) (scaleBins σ B) x - f x) ^ 2) σ
  rw [abs_of_pos (inv_pos.mpr hσ), smul_eq_mul] at h1
  have h2 : ∫ x, (histogram (scaleSample σ X) (scaleBins σ B) (σ * x) - f (σ * x)) ^ 2 =
      σ⁻¹ ^ 2 * lineLoss (scaleDensity σ f) X B := by
    rw [lineLoss, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [scale_histogram hσ, scaleDensity]
    field_simp
  rw [h2] at h1
  rw [lineLoss]
  have h3 : (∫ x, (histogram (scaleSample σ X) (scaleBins σ B) x - f x) ^ 2) =
      σ * (σ⁻¹ ^ 2 * lineLoss (scaleDensity σ f) X B) := by rw [h1]; field_simp
  rw [h3]; field_simp

theorem scale_oracle (hσ : 0 < σ) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    lineOracle f (scaleSample σ X) = σ⁻¹ * lineOracle (scaleDensity σ f) X := by
  rw [lineOracle, lineOracle, Real.mul_iInf_of_nonneg (inv_nonneg.mpr hσ.le)]
  symm
  refine Function.Surjective.iInf_congr
    (fun C : {C : Bins // LineFit X C} => (⟨scaleBins σ C, scale_fit hσ C.2⟩ :
      {C : Bins // LineFit (scaleSample σ X) C})) (fun C => ?_) fun C => scale_loss hσ f X C
  refine ⟨⟨scaleBins σ⁻¹ C, ?_⟩, Subtype.ext ?_⟩
  · have := scale_fit (inv_pos.mpr hσ) C.2
    rwa [scaleSample_mul, inv_mul_cancel₀ hσ.ne', scaleSample_one] at this
  · simp only [scaleBins_mul, mul_inv_cancel₀ hσ.ne', scaleBins_one]

/-! ### The law -/

theorem scale_lineH1 (hσ : 0 < σ) (h : LineH1 f) : LineH1 (scaleDensity σ f) := by
  have hne := hσ.ne'
  have hd : deriv (scaleDensity σ f) = fun x => σ ^ 2 * deriv f (σ * x) := by
    funext x
    have e : scaleDensity σ f = fun x => σ * (fun x => f (σ * x)) x := rfl
    rw [e, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]; ring
  have hdi : Integrable fun x => (σ ^ 2 * deriv f (σ * x)) ^ 2 := by
    simp only [mul_pow]
    exact (h.deriv_sq.comp_mul_left' hne).const_mul _
  refine ⟨⟨fun x => mul_nonneg hσ.le (h.density.nonneg _), ?_, ?_, ?_⟩, fun a b => ?_, ?_⟩
  · exact (h.density.integrable.comp_mul_left' hne).const_mul σ
  · unfold scaleDensity
    rw [integral_const_mul, Measure.integral_comp_mul_left f σ, h.density.total,
      abs_of_pos (inv_pos.mpr hσ), smul_eq_mul, mul_one, mul_inv_cancel₀ hne]
  · simp only [scaleDensity, mul_pow]
    exact (h.density.sq.comp_mul_left' hne).const_mul _
  · have hli : IntervalIntegrable (fun x => σ ^ 2 * deriv f (σ * x)) volume a b := by
      have hm : AEStronglyMeasurable (fun x => σ ^ 2 * deriv f (σ * x)) volume :=
        (((measurable_deriv f).comp (measurable_const_mul σ)).const_mul _).aestronglyMeasurable
      have h1 : LocallyIntegrable (fun x => σ ^ 2 * deriv f (σ * x)) volume :=
        ((memLp_two_iff_integrable_sq hm).mpr hdi).locallyIntegrable one_le_two
      exact (h1.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hF := hli.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => scaleDensity σ f a) a b :=
      (contDiff_const (n := 1)).contDiffOn.absolutelyContinuousOnInterval
    have he : scaleDensity σ f = fun x => scaleDensity σ f a +
        ∫ t in a..x, σ ^ 2 * deriv f (σ * t) := by
      funext x
      have h1 := (h.ac (σ * a) (σ * x)).integral_deriv_eq_sub
      have h2 := intervalIntegral.mul_integral_comp_mul_left (f := deriv f) (a := a) (b := x) σ
      rw [h1] at h2
      rw [intervalIntegral.integral_const_mul, pow_two, mul_assoc, h2, scaleDensity, scaleDensity]
      ring
    rw [he]
    exact hc.add hF
  · rw [hd]; exact hdi

theorem scale_law (hσ : 0 < σ) (hm : Measurable f) :
    MeasurePreserving (fun x => σ * x) (tailLaw (scaleDensity σ f)) (tailLaw f) := by
  refine ⟨measurable_const_mul σ, Measure.ext fun A hA => ?_⟩
  have hA' : MeasurableSet ((fun x => σ * x) ⁻¹' A) := measurable_const_mul σ hA
  rw [Measure.map_apply (measurable_const_mul σ) hA, tailLaw, tailLaw, withDensity_apply _ hA',
    withDensity_apply _ hA]
  conv_rhs => rw [← Real.smul_map_volume_mul_left hσ.ne', Measure.restrict_smul,
    lintegral_smul_measure, setLIntegral_map hA hm.ennreal_ofReal (measurable_const_mul σ),
    abs_of_pos hσ, smul_eq_mul, ← lintegral_const_mul (f := fun x => ENNReal.ofReal (f (σ * x))) _
      (hm.comp (measurable_const_mul σ)).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  rw [scaleDensity, ENNReal.ofReal_mul hσ.le]

theorem scale_sampleLaw (hσ : 0 < σ) (h : LineH1 f) (n : ℕ) :
    MeasurePreserving (scaleSample (n := n) σ) (sampleLaw n (tailLaw (scaleDensity σ f)))
      (sampleLaw n (tailLaw f)) := by
  have := h.density.prob
  have := (scale_lineH1 hσ h).density.prob
  exact measurePreserving_pi _ _ fun _ => scale_law hσ (lineH1_cont h).measurable

theorem measurable_scaleSample (σ : ℝ) : Measurable (scaleSample (n := n) σ) :=
  Measurable.of_eval fun i => (measurable_pi_apply (X := fun _ : Fin n => ℝ) i).const_mul σ

/-! ### The transfer -/

/-- The rule B applied to X/2^j, with the bins scaled back. -/
def levelRule (B : (Fin n → ℝ) → Bins) (j : ℤ) (X : Fin n → ℝ) : Bins :=
  scaleBins (2 ^ j) (B (scaleSample (2 ^ (-j)) X))

theorem scale_back (j : ℤ) (X : Fin n → ℝ) :
    scaleSample ((2:ℝ) ^ j) (scaleSample (2 ^ (-j)) X) = X := by
  rw [scaleSample_mul, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), add_neg_cancel, zpow_zero,
    scaleSample_one]

theorem level_fit {B : (Fin n → ℝ) → Bins} (hB : ∀ X, LineFit X (B X)) (j : ℤ) (X : Fin n → ℝ) :
    LineFit X (levelRule B j X) := by
  have h := scale_fit (show (0:ℝ) < 2 ^ j by positivity) (hB (scaleSample (2 ^ (-j)) X))
  rwa [scale_back] at h

theorem level_loss (B : (Fin n → ℝ) → Bins) (j : ℤ) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    lineLoss f X (levelRule B j X) = 2 ^ (-j) * lineLoss (scaleDensity (2 ^ j) f)
      (scaleSample (2 ^ (-j)) X) (B (scaleSample (2 ^ (-j)) X)) := by
  have h := scale_loss (show (0:ℝ) < 2 ^ j by positivity) f (scaleSample (2 ^ (-j)) X)
    (B (scaleSample (2 ^ (-j)) X))
  rwa [scale_back, ← zpow_neg] at h

/-- For a fixed scale the rule still attains the constant of the oracle. -/
theorem level_sharp (h : LineH1 f) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hm : ∀ n, ∀ f : ℝ → ℝ, Integrable f → (Integrable fun x => f x ^ 2) →
      Measurable fun X => lineLoss f X (B n X))
    (hs : ∀ f : ℝ → ℝ, LineH1 f →
      (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
        atTop (𝓝 (lineLimit f))) (j : ℤ) :
    (∀ n, Measurable fun X => lineLoss f X (levelRule (B n) j X)) ∧
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (levelRule (B n) j X))
      (sampleLaw n (tailLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, lineLoss f X (levelRule (B n) j X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 (lineLimit f)) := by
  set σ : ℝ := 2 ^ j with hσd
  have hσ : 0 < σ := by positivity
  have hg := scale_lineH1 hσ h
  obtain ⟨s1, s2⟩ := hs _ hg
  have m1 (n : ℕ) : Measurable fun X => lineLoss f X (levelRule (B n) j X) := by
    simp_rw [level_loss]
    exact ((hm n _ hg.density.integrable hg.density.sq).comp (measurable_scaleSample _)).const_mul _
  have e1 (n : ℕ) (Y : Fin n → ℝ) : lineLoss f (scaleSample σ Y) (levelRule (B n) j (scaleSample σ Y)) =
      σ⁻¹ * lineLoss (scaleDensity σ f) Y (B n Y) := by
    have : scaleSample (2 ^ (-j)) (scaleSample σ Y) = Y := by
      rw [scaleSample_mul, zpow_neg, inv_mul_cancel₀ hσ.ne', scaleSample_one]
    rw [level_loss, this, zpow_neg]
  have hp (n : ℕ) := scale_sampleLaw hσ h n
  have e2 (n : ℕ) : ∫ X, lineLoss f X (levelRule (B n) j X) ∂sampleLaw n (tailLaw f) =
      σ⁻¹ * ∫ Y, lineLoss (scaleDensity σ f) Y (B n Y) ∂sampleLaw n (tailLaw (scaleDensity σ f)) := by
    rw [← (hp n).map_eq, integral_map (hp n).measurable.aemeasurable (m1 n).aestronglyMeasurable,
      ← integral_const_mul]
    simp_rw [e1]
  have e3 (n : ℕ) : ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f) =
      σ⁻¹ * ∫ Y, lineOracle (scaleDensity σ f) Y ∂sampleLaw n (tailLaw (scaleDensity σ f)) := by
    have ho := (lineOracle_integrable h n).aestronglyMeasurable
    rw [← (hp n).map_eq] at ho ⊢
    rw [integral_map (hp n).measurable.aemeasurable ho, ← integral_const_mul]
    simp_rw [scale_oracle hσ]
  have hlim : σ⁻¹ * lineLimit (scaleDensity σ f) = lineLimit f := by
    refine tendsto_nhds_unique ?_ (line_sharp_risk h).2.2.2
    refine ((line_sharp_risk hg).2.2.2.const_mul σ⁻¹).congr fun n => ?_
    rw [e3 n]; ring
  refine ⟨m1, s1.mono fun n hn => ?_, ?_⟩
  · rw [← (hp n).map_eq, integrable_map_measure (m1 n).aestronglyMeasurable
      (hp n).measurable.aemeasurable]
    refine (hn.const_mul σ⁻¹).congr (ae_of_all _ fun Y => ?_)
    exact (e1 n Y).symm
  · rw [← hlim]
    refine (s2.const_mul σ⁻¹).congr fun n => ?_
    rw [e2 n]; ring

/-- The weight 1 + 2^{-k} where |k| > K. -/
def scaleWeight (K : ℕ) (k : (Fin n → ℝ) → ℤ) (X : Fin n → ℝ) : ℝ :=
  if (K:ℤ) < |k X| then 1 + (2:ℝ) ^ (-k X) else 0

theorem scaleWeight_nonneg (K : ℕ) (k : (Fin n → ℝ) → ℤ) (X : Fin n → ℝ) :
    0 ≤ scaleWeight K k X := by unfold scaleWeight; split <;> positivity

/-- The scale 2^(k n) stays bounded and bounded away from zero, up to very small probabilities. -/
def ScaleTight (f : ℝ → ℝ) (k : ∀ n : ℕ, (Fin n → ℝ) → ℤ) : Prop := ∃ K : ℕ, ∀ p : ℕ,
  (∀ᶠ n : ℕ in atTop, Integrable (scaleWeight K (k n)) (sampleLaw n (tailLaw f))) ∧
  Tendsto (fun n : ℕ => (n:ℝ) ^ p * ∫ X, scaleWeight K (k n) X ∂sampleLaw n (tailLaw f))
    atTop (𝓝 0)

theorem histogram_sq (X : Fin n → ℝ) (B : Bins) :
    lineLoss (fun _ => 0) X B = ∫ x, histogram X B x ^ 2 := by simp only [lineLoss, sub_zero]

theorem measurable_scale {L : (Fin n → ℝ) → ℤ} (hL : Measurable L)
    {F : ℤ → (Fin n → ℝ) → ℝ} (hF : ∀ j, Measurable (F j)) : Measurable fun X => F (L X) X := by
  have h : Measurable fun q : ℤ × (Fin n → ℝ) => F q.1 q.2 := measurable_from_prod_countable_right hF
  exact h.comp (hL.prodMk measurable_id)

/-- A crude bound for the loss after a change of scale. -/
theorem level_crude (h : LineH1 f) (B : (Fin n → ℝ) → Bins) {M : ℝ}
    (hM : ∀ X, ∫ x, histogram X (B X) x ^ 2 ≤ M) (j : ℤ) (X : Fin n → ℝ) :
    lineLoss f X (levelRule B j X) ≤ 2 * (2 ^ (-j) * M) + 2 * ∫ x, f x ^ 2 := by
  have mH := histogram_mem X (levelRule B j X)
  have i1 : Integrable fun x => 2 * histogram X (levelRule B j X) x ^ 2 := mH.integrable_sq.const_mul 2
  have i2 : Integrable fun x => 2 * f x ^ 2 := h.density.sq.const_mul 2
  have i3 : Integrable fun x => (histogram X (levelRule B j X) x - f x) ^ 2 :=
    (mH.sub (slopePair h).usq).integrable_sq
  have h6 : lineLoss f X (levelRule B j X) ≤
      2 * (∫ x, histogram X (levelRule B j X) x ^ 2) + 2 * ∫ x, f x ^ 2 := by
    rw [lineLoss, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono i3 (i1.add i2) fun x => ?_
    dsimp only
    nlinarith [sq_nonneg (histogram X (levelRule B j X) x + f x)]
  have h7 : ∫ x, histogram X (levelRule B j X) x ^ 2 ≤ 2 ^ (-j) * M := by
    have e : scaleDensity (2 ^ j) (fun _ => 0) = fun _ => 0 := funext fun _ => mul_zero _
    rw [← histogram_sq, level_loss, e, histogram_sq]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  linarith

/-- **Change of scale.** A rule that is sharp for all densities in H¹(ℝ) stays sharp if the sample is
first divided by a scale 2^k computed from it. -/
theorem scale_transfer (h : LineH1 f) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hm : ∀ n, ∀ f : ℝ → ℝ, Integrable f → (Integrable fun x => f x ^ 2) →
      Measurable fun X => lineLoss f X (B n X))
    (hs : ∀ f : ℝ → ℝ, LineH1 f →
      (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
        atTop (𝓝 (lineLimit f)))
    (hB : ∀ n ≥ 1, ∀ X, LineFit X (B n X)) {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hsz : ∀ᶠ n : ℕ in atTop, ∀ X, ∫ x, histogram X (B n X) x ^ 2 ≤ C * n ^ p)
    {k : ∀ n : ℕ, (Fin n → ℝ) → ℤ} (hk : ∀ n, Measurable (k n)) (ht : ScaleTight f k) :
    (∀ n, Measurable fun X => lineLoss f X (levelRule (B n) (k n X) X)) ∧
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (levelRule (B n) (k n X) X))
      (sampleLaw n (tailLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, lineLoss f X (levelRule (B n) (k n X) X) ∂sampleLaw n (tailLaw f))
        atTop (𝓝 (lineLimit f)) := by
  obtain ⟨K, hK⟩ := ht
  have hl := level_sharp h hm hs
  have hmeas (n : ℕ) : Measurable fun X => lineLoss f X (levelRule (B n) (k n X) X) := by
    exact measurable_scale (F := fun j X => lineLoss f X (levelRule (B n) j X)) (hk n)
      fun j => (hl j).1 n
  set J := Finset.Icc (-(K:ℤ)) K
  set F := ∫ x, f x ^ 2
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  let W (n : ℕ) (X : Fin n → ℝ) : ℝ := scaleWeight K (k n) X
  have hW (n : ℕ) (X : Fin n → ℝ) : 0 ≤ W n X := scaleWeight_nonneg K (k n) X
  set c := 2 * F + 2 * C
  have hc : 0 ≤ c := by positivity
  let U (n : ℕ) (X : Fin n → ℝ) : ℝ := lineOracle f X +
    ∑ j ∈ J, (lineLoss f X (levelRule (B n) j X) - lineOracle f X) + c * ((n:ℝ) ^ p * W n X)
  have hU : ∀ᶠ n : ℕ in atTop, ∀ X, lineLoss f X (levelRule (B n) (k n X) X) ≤ U n X := by
    filter_upwards [hsz, eventually_ge_atTop 1] with n hn hn1 X
    have h1 (j : ℤ) : 0 ≤ lineLoss f X (levelRule (B n) j X) - lineOracle f X :=
      sub_nonneg.mpr (lineOracle_le f (level_fit (hB n hn1) j X))
    have h2 : 0 ≤ c * ((n:ℝ) ^ p * W n X) := by have := hW n X; positivity
    by_cases hj : (K:ℤ) < |k n X|
    · have h3 : W n X = 1 + (2:ℝ) ^ (-k n X) := ite_eq_left hj
      have h4 := Finset.sum_nonneg fun j (_ : j ∈ J) => h1 j
      have h5 := lineOracle_nonneg f X
      have h6 := level_crude h (B n) hn (k n X) X
      have h8 : (1:ℝ) ≤ (n:ℝ) ^ p := one_le_pow₀ (by exact_mod_cast hn1)
      have h9 : 0 ≤ (2:ℝ) ^ (-k n X) := by positivity
      have h10 : 2 * F ≤ 2 * F * (n:ℝ) ^ p := le_mul_of_one_le_right (by positivity) h8
      have h11 : 0 ≤ 2 * F * ((n:ℝ) ^ p * 2 ^ (-k n X)) := by positivity
      have h12 : 0 ≤ 2 * C * (n:ℝ) ^ p := by positivity
      simp only [U, h3, c]
      linarith
    · have hmem : k n X ∈ J := by
        rw [not_lt, abs_le] at hj; exact Finset.mem_Icc.mpr hj
      have h3 := Finset.single_le_sum (fun j _ => h1 j) hmem
      simp only [U]
      linarith
  have ho (n : ℕ) := lineOracle_integrable h n
  have hi : ∀ᶠ n : ℕ in atTop, (∀ j ∈ J, Integrable (fun X => lineLoss f X (levelRule (B n) j X))
      (sampleLaw n (tailLaw f))) ∧ Integrable (W n) (sampleLaw n (tailLaw f)) :=
    ((Finset.eventually_all J).mpr fun j _ => (hl j).2.1).and (hK (p + 1)).1
  have hUi : ∀ᶠ n : ℕ in atTop, Integrable (U n) (sampleLaw n (tailLaw f)) ∧
      ∫ X, U n X ∂sampleLaw n (tailLaw f) = (∫ X, lineOracle f X ∂sampleLaw n (tailLaw f)) +
        ∑ j ∈ J, ((∫ X, lineLoss f X (levelRule (B n) j X) ∂sampleLaw n (tailLaw f)) -
          ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f)) +
        c * ((n:ℝ) ^ p * ∫ X, W n X ∂sampleLaw n (tailLaw f)) := by
    filter_upwards [hi] with n hn
    have i1 := integrable_finsetSum J fun j hj => (hn.1 j hj).sub (ho n)
    have i2 : Integrable (fun X => c * ((n:ℝ) ^ p * W n X)) (sampleLaw n (tailLaw f)) :=
      (hn.2.const_mul _).const_mul _
    have i3 : Integrable (fun X => ∑ j ∈ J, (lineLoss f X (levelRule (B n) j X) - lineOracle f X))
      (sampleLaw n (tailLaw f)) := i1
    have i4 : Integrable (fun X => lineOracle f X + ∑ j ∈ J,
      (lineLoss f X (levelRule (B n) j X) - lineOracle f X)) (sampleLaw n (tailLaw f)) := (ho n).add i3
    refine ⟨i4.add i2, ?_⟩
    simp only [U]
    rw [integral_add i4 i2, integral_add (ho n) i3, integral_const_mul,
      integral_const_mul]
    congr 2
    have i5 (j : ℤ) (hj : j ∈ J) : Integrable (fun X => lineLoss f X (levelRule (B n) j X) -
      lineOracle f X) (sampleLaw n (tailLaw f)) := (hn.1 j hj).sub (ho n)
    rw [integral_finsetSum J i5]
    exact Finset.sum_congr rfl fun j hj => integral_sub (hn.1 j hj) (ho n)
  have hint : ∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (levelRule (B n) (k n X) X))
      (sampleLaw n (tailLaw f)) := by
    filter_upwards [hU, hUi] with n h1 h2
    exact h2.1.mono' (hmeas n).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (lineLoss_nonneg _ _ _)]; exact h1 X)
  refine ⟨hmeas, hint, ?_⟩
  have hO := (line_sharp_risk h).2.2.2
  have hz : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ((n:ℝ) ^ p * ∫ X, W n X ∂sampleLaw n (tailLaw f)))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ (hK (p + 1)).2
    · have h0 : 0 ≤ ∫ X, W n X ∂sampleLaw n (tailLaw f) := integral_nonneg (f := W n) (hW n)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : (n:ℝ)^(2/3:ℝ) ≤ n := by
        have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
        calc (n:ℝ)^(2/3:ℝ) ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
          _ = n := Real.rpow_one _
      have h3 : 0 ≤ (n:ℝ) ^ p * ∫ X, W n X ∂sampleLaw n (tailLaw f) :=
        mul_nonneg (by positivity) (integral_nonneg (f := W n) (hW n))
      calc _ ≤ (n:ℝ) * ((n:ℝ) ^ p * ∫ X, W n X ∂sampleLaw n (tailLaw f)) :=
            mul_le_mul_of_nonneg_right h1 h3
        _ = _ := by rw [pow_succ]; ring
  have hup := (hO.add (tendsto_finsetSum J fun j _ => (hl j).2.2.sub hO)).add (hz.const_mul c)
  simp only [sub_self, Finset.sum_const_zero, add_zero, mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hO hup ?_ ?_
  · filter_upwards [hint, eventually_ge_atTop 1] with n h1 hn
    exact mul_le_mul_of_nonneg_left (integral_mono (ho n) h1 fun X =>
      lineOracle_le f (level_fit (hB n hn) _ X)) (by positivity)
  · filter_upwards [hint, hU, hUi] with n h1 h2 h3
    refine (mul_le_mul_of_nonneg_left (integral_mono h1 h3.1 h2)
      (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))).trans (le_of_eq ?_)
    rw [h3.2, mul_add, mul_add, Finset.mul_sum]
    simp only [mul_sub]
    ring

end OracleCount.LineSlope
