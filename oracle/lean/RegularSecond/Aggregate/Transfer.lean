module

public import RegularSecond.Aggregate.Curvature

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

private theorem likely_low (hf : UnitDensity f f') {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => lossAt f (pick X) X ≤ floorRisk f' n - (1-ε)*unitScale f f' n := by
  have hx : Likely f fun n X => FindsBest f (empiricalUnit n) X := exact_empirical_unit hf
  apply (hx.and (loss_lower noise_facts hf he)).mono
  filter_upwards [pick_spec hf] with n hs0 X hX
  obtain ⟨⟨m,hm,_,hs,hl⟩,k,hk,h⟩ := hX
  have heq : pick X = m := by
    by_contra hn
    exact (hs _ (hs0.2 X).1.1 hn).not_ge ((hs0.2 X).1.2 m hm)
  rw [heq]
  rcases eq_or_ne k m with rfl | hne
  · exact h
  · exact (hl k hk hne).le.trans h

private theorem rounded_risk (hf : UnitDensity f f') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let k := ⌈bestCount f' n⌉₊
      0 < k ∧ riskAt f n k ≤ floorRisk f' n + ε * unitScale f f' n ∧
      floorRisk f' n - ε * unitScale f f' n ≤ riskAt f n k := by
  have hA := hf.nonuniform
  obtain ⟨C, hC, hR⟩ := hf.risk_expansion
  obtain ⟨B, hB, hE⟩ := near_error hA hC
  filter_upwards [hE, unitScale_pos hf.toUnitH1, small_scale hf.toUnitH1 (B + 4) hε,
    ceil_facts hA, eventually_ge_atTop 1, (tendsto_bestCount hA).eventually_ge_atTop 1]
    with n e2 hγ e3 e4 e5 e6
  have hn : (0:ℝ) < n := by exact_mod_cast e5
  obtain ⟨c1, c2⟩ := e4
  set k := ⌈bestCount f' n⌉₊
  have hk : 0 < k := c1.pos hA e5
  set M := bestCount f' n
  set γ := unitScale f f' n
  have R1 := (abs_le.mp (hR n k e5 hk)).2
  have R2 := e2 k c1
  have R3 : (0:ℝ) ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  have R4 : 4 / (M * n) ≤ 4 * (√M / n) := by
    have a2 : 1 ≤ √M := Real.one_le_sqrt.mpr e6
    calc _ ≤ 4 / (1 * (n:ℝ)) := by gcongr
      _ = 4 * (1 / (n:ℝ)) := by rw [one_mul, mul_one_div]
      _ ≤ _ := by gcongr
  have ek : smoothRisk f' n k = floorRisk f' n + gap f' n k := by rw [gap]; ring
  have Rl := (abs_le.mp (hR n k e5 hk)).1
  have hg := gap_nonneg hA e5 (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  have : 0 ≤ √M / n := by positivity
  exact ⟨hk, by linarith, by linarith⟩

private theorem mean_lower {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {U : α → ℝ} (hi : Integrable U μ)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x) {P : α → Prop} {δ t : ℝ} (ht : 0 ≤ t)
    (hp : μ.real {x | ¬ P x} ≤ δ) (h : ∀ x, P x → t ≤ U x) :
    t * (1-δ) ≤ ∫ x, U x ∂μ := by
  let B := toMeasurable μ {x | ¬ P x}
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have hp' : μ.real B ≤ δ := by simpa only [B, Measure.real, measure_toMeasurable] using hp
  have hle : 1-δ ≤ μ.real {x | t ≤ U x} := by
    apply le_trans _ (measureReal_mono (show Bᶜ ⊆ {x | t ≤ U x} from by
      intro x hx
      exact h x (by by_contra hn; exact hx (subset_toMeasurable _ _ hn))))
    rw [probReal_compl_eq_one_sub hb]
    linarith
  exact (mul_le_mul_of_nonneg_left hle ht).trans
    (mul_meas_ge_le_integral_of_nonneg hu hi t)


/-- Exact recovery converts the comparison into a little-o expected regret.
The slack in the comparison is nonnegative and is typically at least
(D + 1 - 5δ)γ. Its mean can therefore absorb the full leading term. -/
theorem regret_of_tracks (hf : UnitDensity f f') (ht : Tracks f f') :
    Tendsto (fun n => (∫ X, regret f pick X ∂sampleLaw f n) / unitScale f f' n)
      atTop (𝓝 0) := by
  obtain ⟨D,hD,Z,hz,hl⟩ := tracked_loss hf ht
  obtain ⟨_,_,hr⟩ := empirical_regret hf
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := min (1/6) (ε/(D+11))
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1/6 := min_le_left _ _
  have hd2 : δ*(D+11) ≤ ε := (le_div_iff₀ (by positivity : 0 < D+11)).mp (min_le_right _ _)
  have FD := (noise_facts f f' hf).2 0 lossWeights 0 lossWeights_zero
  have hpoint : Likely f fun n X =>
      |quadPart 0 lossWeights f ⌈bestCount f' n⌉₊ X| ≤ δ * unitScale f f' n := by
    simpa only [Likely, not_le, form, zero_mul, add_zero] using FD.point _ hd
  filter_upwards [hr, hl, hz.small hf.toUnitH1 hd, rounded_risk hf hd,
    unitGain_upper noise_facts hf hd, unitScale_pos hf.toUnitH1, pick_spec hf, menu_pos,
    eventually_ge_atTop 1, ((likely_low hf hd).and
      ((likely_inside hf.toUnitH1).and hpoint)).real_lt hd]
    with n hR hL hZ hk hg hγ hs hp hn hprob
  have := hf.isProbability_sample n
  let k := ⌈bestCount f' n⌉₊
  let γ := unitScale f f' n
  let F := floorRisk f' n
  let P := sampleLaw f n
  obtain ⟨hk0,hku,hkl⟩ := hk
  have hi := integrable_lossAt hf.toUnitH1 hk0 hn
  have hj := integrable_least hf.toUnitH1 hn
  let U := fun X => (2 * lossAt f k X + (D*γ-F)) + Z ⟨n,X⟩ - (least f X + regret f pick X)
  have hconst : Integrable (fun _ => D*γ-F) P := integrable_const _
  have iU : Integrable U P :=
    (((hi.const_mul 2).add hconst).add hZ.1).sub (hj.add hR.1)
  have hU : ∀ᵐ X ∂P, 0 ≤ U X := by
    filter_upwards [hL] with X hX
    unfold U regret k γ F
    linarith only [hX _ (hs.2 X).1]
  have hlow : (D+1-5*δ)*γ * (1-δ) ≤ ∫ X, U X ∂P := by
    apply mean_lower iU hU (mul_nonneg (by linarith) hγ.le) hprob.le
    rintro X ⟨h1,h2,h3⟩
    unfold U regret k γ F
    rw [lossAt_split hf.toUnitH1 hk0 hn h2]
    linarith only [h1, (abs_le.mp h3).1, hkl, hz.1 ⟨n,X⟩]
  have eq : (∫ X, U X ∂P) = 2*riskAt f n k + (D*γ-F) +
      (∫ X, Z ⟨n,X⟩ ∂P) - ((∫ X, least f X ∂P) + ∫ X, regret f pick X ∂P) := by
    unfold U
    erw [integral_sub (((hi.const_mul 2).add hconst).add hZ.1) (hj.add hR.1),
      integral_add ((hi.const_mul 2).add hconst) hZ.1, integral_add (hi.const_mul 2) hconst,
      integral_add hj hR.1, integral_const_mul, integral_const]
    simp only [P, probReal_univ, one_smul]
    rfl
  rw [eq] at hlow
  have hn0 : 0 ≤ ∫ X, regret f pick X ∂P := integral_nonneg fun X =>
    sub_nonneg.mpr (least_le f (hp _ (hs.2 X).1.1) X)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn0 hγ.le), div_lt_iff₀ hγ]
  unfold P k γ F at hlow
  linarith only [hlow, hg, hku, hZ.2, mul_le_mul_of_nonneg_right hd2 hγ.le,
    mul_pos hd hγ, mul_nonneg (sq_nonneg δ) hγ.le]

/-- Fraction of the hindsight gain captured by the empirical selector. -/
theorem gain_of_tracks (hf : UnitDensity f f') (ht : Tracks f f') :
    Tendsto (fun n => (unitRisk f n - ∫ X, lossAt f (pick X) X ∂sampleLaw f n) /
      unitScale f f' n) atTop (𝓝 1) := by
  obtain ⟨_,_,hr⟩ := empirical_regret hf
  have h := ((hindsight_unit f f' hf).2).sub (regret_of_tracks hf ht)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hr, eventually_ge_atTop 1] with n hR hn
  have hi := integrable_least hf.toUnitH1 hn
  have eq : (fun X : Fin n → ℝ => lossAt f (pick X) X) = regret f pick + least f := by
    ext X
    simp [regret]
  erw [eq, integral_add hR.1 hi]
  unfold unitGain least
  ring

end OracleCount.RegularSecond.Aggregate
