module

public import GeneralPilot.Compact

/-! # Risk and counts of histograms fitted to an accurate pilot

If the pilot has risk o(n^{-2/3}) then the fitted histogram has the risk of the oracle, up to
o(n^{-2/3}). All near fits at once have at most V occupied bins, where E V = O(n^{2/3}). Neither
result needs the sharp constant of the oracle risk. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot
variable {f : ℝ → ℝ} {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {τ : ℕ → ℝ}
  {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

theorem sampleLaw_prob (h : H1Density f) (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := by
  have := h.prob; infer_instance

/-- The scaled mean of the pilot error tends to zero. -/
theorem pilotErr_lim (h : H1Density f) (hg : PilotRisk f g)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, Integrable (fun X => pilotErr (g n X) f (τ n)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, pilotErr (g n X) f (τ n) ∂sampleLaw f n)
        atTop (𝓝 0) := by
  have hp := sampleLaw_prob h
  refine ⟨hg.int.mono fun n hi => (hi.const_mul 2).add (integrable_const _), ?_⟩
  have h1 := (hg.lim.const_mul 2).add (hτ.div_const 2)
  simp only [mul_zero, zero_div, add_zero] at h1
  refine h1.congr' (hg.int.mono fun n hi => ?_)
  unfold pilotErr
  beta_reduce
  rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  ring

/-- A measurable loss of a near fit is integrable as soon as the pilot error is. -/
theorem fit_integrable (h : H1Density f) (hg : PilotRisk f g) (h0 : ∀ n, 0 ≤ τ n)
    (hB : ∀ n, ∀ᵐ X ∂sampleLaw f n, PilotNear (g n X) X (B n X) (τ n))
    (hm : ∀ n, AEStronglyMeasurable (fun X => histLoss f X (B n X)) (sampleLaw f n)) :
    ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) := by
  have hp := sampleLaw_prob h
  obtain ⟨C, -, hC⟩ := oracle_risk h
  filter_upwards [hg.int, eventually_ge_atTop 1] with n hi hn
  have hb : Integrable (fun X => 2 * oracleLoss f X + 8 * (2 * sqDist (g n X) f + τ n / 2))
      (sampleLaw f n) :=
    ((hC n hn).1.const_mul 2).add (((hi.const_mul 2).add (integrable_const _)).const_mul 8)
  refine hb.mono' (hm n) ?_
  filter_upwards [hB n] with X hX
  rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
  exact hX.loss_le (h0 n) (h1_memLp h) ((hg.l2 n).memLp X)

/-- **The excess risk vanishes at the rate n^{-2/3}.** B is any selection of near fits to the
pilot whose loss is measurable. The pilot may use the same sample. The oracle loss is integrable
for n ≥ 1 by `oracle_risk`, so the last integral is a true difference of risks. -/
theorem compact_excess (h : H1Density f) (hg : PilotRisk f g) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hB : ∀ n, ∀ᵐ X ∂sampleLaw f n, PilotNear (g n X) X (B n X) (τ n))
    (hm : ∀ n, AEStronglyMeasurable (fun X => histLoss f X (B n X)) (sampleLaw f n)) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) := by
  have hs := fit_integrable h hg h0 hB hm
  refine ⟨hs, ?_⟩
  obtain ⟨C, hC0, hC⟩ := oracle_risk h
  obtain ⟨hei, hel⟩ := pilotErr_lim h hg hτ
  have hnn (n : ℕ) : 0 ≤ (n:ℝ)^(2/3:ℝ) *
      ∫ X, (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n :=
    mul_nonneg (by positivity) (integral_nonneg_of_ae ((hB n).mono fun X hX =>
      sub_nonneg.mpr (oracleLoss_le f X hX.1)))
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hnn n),
    fun ε hε => ?_⟩
  set η := ε / (8 * C)
  have hη : 0 < η := by positivity
  have e2 := (hel.const_mul (2 / η + 4)).eventually
    (gt_mem_nhds (show (2 / η + 4) * 0 < ε / 2 by rw [mul_zero]; positivity))
  filter_upwards [hs, hei, e2, eventually_ge_atTop 1] with n h1 h2 h3 hn
  obtain ⟨ho, hoC⟩ := hC n hn
  have hi : ∫ X, (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n ≤
      2 * η * ∫ X, oracleLoss f X ∂sampleLaw f n +
        (2 / η + 4) * ∫ X, pilotErr (g n X) f (τ n) ∂sampleLaw f n := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (ho.const_mul _) (h2.const_mul _)]
    refine integral_mono_ae (h1.sub ho) ((ho.const_mul _).add (h2.const_mul _)) ?_
    filter_upwards [hB n] with X hX
    exact hX.excess (h0 n) (h1_memLp h) ((hg.l2 n).memLp X) hη
  have h4 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
  have h5 := mul_le_mul_of_nonneg_left hoC (by positivity : 0 ≤ 2 * η)
  have h6 : 2 * η * C = ε / 4 := by simp only [η]; field_simp; norm_num
  linarith

/-- **Sharp risk, conditional on the oracle limit.** The limit ℓ of the scaled oracle risk is a
hypothesis. It is not proved here. -/
theorem compact_risk_of_oracle (h : H1Density f) (hg : PilotRisk f g) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hB : ∀ n, ∀ᵐ X ∂sampleLaw f n, PilotNear (g n X) X (B n X) (τ n))
    (hm : ∀ n, AEStronglyMeasurable (fun X => histLoss f X (B n X)) (sampleLaw f n)) {ℓ : ℝ}
    (hℓ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n)
      atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n)
      atTop (𝓝 ℓ) := by
  obtain ⟨hs, hl⟩ := compact_excess h hg h0 hτ hB hm
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have h1 := hl.add hℓ
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hs, eventually_ge_atTop 1] with n hi hn
  rw [integral_sub hi (hC n hn).1]; ring

/-- **One integrable bound for the counts of all near fits at once.** -/
theorem compact_count_upper (h : H1Density f) (hg : PilotRisk f g) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, Integrable V (sampleLaw f n) ∧
      (∫ X, V X ∂sampleLaw f n) ≤ C * (n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, PilotNear (g n X) X B (τ n) → (occupied X B : ℝ) ≤ V X := by
  obtain ⟨M, hM, hmaj⟩ := h.dens.majorant
  obtain ⟨C, hC0, hC⟩ := oracle_risk h
  obtain ⟨hei, hel⟩ := pilotErr_lim h hg hτ
  refine ⟨M + 24 * (2 * C + 8), by positivity, ?_⟩
  filter_upwards [hei, hel.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 8]
    with n h1 h2 hn8
  obtain ⟨hT0, hn, he⟩ := cube_scale n
  have hT : 2 ≤ (n:ℝ)^(1/3:ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hT0 ?_
    rw [← hn]; norm_num; exact_mod_cast hn8
  have hV := hmaj n _ hT hn
  rw [h.law_ext] at hV
  obtain ⟨V, hVi, hVe, hV⟩ := hV
  obtain ⟨ho, hoC⟩ := hC n (by omega)
  rw [← he] at h2 hoC ⊢
  set T := (n:ℝ)^(1/3:ℝ)
  let W (X : Fin n → ℝ) := 2 * oracleLoss f X + 8 * pilotErr (g n X) f (τ n)
  have hW : Integrable W (sampleLaw f n) := (ho.const_mul 2).add (h1.const_mul 8)
  have hWe : T^2 * ∫ X, W X ∂sampleLaw f n ≤ 2 * C + 8 := by
    unfold W
    rw [integral_add (ho.const_mul 2) (h1.const_mul 8), integral_const_mul, integral_const_mul]
    linarith
  have hWi : Integrable (fun X => 24 * T * ((n:ℝ) * W X)) (sampleLaw f n) :=
    (hW.const_mul _).const_mul _
  refine ⟨fun X => V X + 24 * T * ((n:ℝ) * W X), hVi.add hWi, ?_, ?_⟩
  · rw [integral_add hVi hWi, integral_const_mul, integral_const_mul]
    have h3 := mul_le_mul_of_nonneg_left hWe (by positivity : 0 ≤ 24 * T^2)
    have h4 : 24 * T * ((n:ℝ) * ∫ X, W X ∂sampleLaw f n) =
        24 * T^2 * (T^2 * ∫ X, W X ∂sampleLaw f n) := by rw [hn]; ring
    rw [h4]
    linarith
  · filter_upwards [hV] with X hX B hB
    refine (hX _ B hB.1).trans ?_
    rw [histLoss_ext]
    have h3 : histLoss f X B ≤ W X := hB.loss_le (h0 n) (h1_memLp h) ((hg.l2 n).memLp X)
    gcongr

end OracleCount.GeneralPilot
