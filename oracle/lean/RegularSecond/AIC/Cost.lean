module
public import RegularSecond.AIC.Ranking

/-! # Lower bound for the cost of unrestricted least-squares selection
See oracle/notes/regular-ranking.md section 15.2. An unrestricted
minimizer is either a menu minimizer or has large loss by curvature. -/
open Filter MeasureTheory Real Asymptotics
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ}

theorem scale_small (hf : UnitH1 f f') {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, unitScale f f' n ≤ c * floorRisk f' n := by
  let q := √(∫ x in (0:ℝ)..1, f x ^ 2)
  have hq : 0 < q := norm_pos_of hf
  have hM := tendsto_bestCount hf.nonuniform
  have ht := (isLittleO_log_id_atTop.comp_tendsto hM).def
    (show 0 < (c/q)^2 by positivity)
  filter_upwards [ht, hM.eventually_ge_atTop 1] with n h hn
  set M := bestCount f' n
  have hm : 0 < M := by linarith
  change ‖log M‖ ≤ (c/q)^2 * ‖M‖ at h
  rw [Real.norm_of_nonneg (log_nonneg hn), Real.norm_of_nonneg hm.le] at h
  have hs : √(M * log M) ≤ c/q*M := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left h hm.le).trans_eq (by ring)⟩
  change q * √(M * log M) / n ≤ c * (3/2*M/n)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ q * (c/q*M) := by gcongr
    _ = c * M := by field_simp
    _ ≤ _ := by nlinarith

def Wins (score : ∀ {n : ℕ}, ℕ → (Fin n → ℝ) → ℝ) {n : ℕ} (X : Fin n → ℝ) (m : ℕ) :=
  0 < m ∧ ∀ k : ℕ, 0 < k → score m X ≤ score k X

/-- Even if an unrestricted winner falls outside the menu, its cost
relative to the best fixed risk is at least the menu cost, in probability. -/
theorem unrestricted_cost (hf : UnitDensity f f')
    {score : ∀ {n : ℕ}, ℕ → (Fin n → ℝ) → ℝ} (hs : MenuShare f f' (@score))
    {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => ∀ m, Wins (@score) X m →
      unitRisk f n + (-share f f' - ε) * unitScale f f' n ≤ lossAt f m X := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨c,B,C,D,δ,hδ,_,_,hD,hP,hL⟩ := loss_curvature (noise_facts f f' hf).1 hf
  have ht : Likely f fun _ X => Tame f c B C X := by
    have h : Tendsto (fun n : ℕ => ENNReal.ofReal (C/n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => zero_le) hP
  have hw : Likely f fun n X => ¬ ∃ m ∈ menu n,
      (∀ k ∈ menu n, score m X ≤ score k X) ∧
      ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - share f f'| := by
    simpa only [Likely, not_not] using hs ε he
  let K := D + 2 + |share f f'|
  have hK : 0 < K := by unfold K; positivity
  refine ((hw.and ht).and (likely_inside hf.toUnitH1)).mono ?_
  filter_upwards [hL, near_menu hA, menu_pos, unitRisk_near hf one_pos,
    unitScale_pos hf.toUnitH1, eventually_ge_atTop 1,
    scale_small hf.toUnitH1 (show 0 < δ / (10*K) by positivity)]
    with n hl hm hp hr hγ hn hsmall X hx m hwin
  obtain ⟨⟨hgood,htame⟩,hin⟩ := hx
  by_cases h : m ∈ menu n
  · have hgood' : (unitRisk f n - lossAt f m X) / unitScale f f' n - share f f' ≤ ε := by
      by_contra! hbad
      exact hgood ⟨m,h,fun k hk => hwin.2 k (hp k hk), hbad.trans_le (le_abs_self _)⟩
    have hh := (div_le_iff₀ hγ).mp (sub_le_iff_le_add.mp hgood')
    linarith
  · have hfar : ¬ CloseTo f' n m := fun a => h (hm m a)
    have hgap := gap_far hA hn (Nat.cast_pos.mpr hwin.1 : (0:ℝ) < m) (not_le.mp hfar)
    have hfloor : floorRisk f' n / 10 ≤ gap f' n m := by
      have hnon := gap_nonneg hA hn (Nat.cast_pos.mpr hwin.1 : (0:ℝ) < m)
      unfold gap at hgap hnon ⊢
      linarith
    have hk : K * unitScale f f' n ≤ δ * gap f' n m := by
      calc
        _ ≤ K * (δ / (10*K) * floorRisk f' n) := by gcongr
        _ = δ * (floorRisk f' n / 10) := by field_simp
        _ ≤ _ := by gcongr
    have hk' : D + 1 - share f f' - ε ≤ K := by
      unfold K
      linarith [neg_le_abs (share f f')]
    linarith [(hl X hin htame m hwin.1).2, (abs_le.mp hr).2,
      mul_le_mul_of_nonneg_right hk' hγ.le]

/-- Any integrable unrestricted winner pays at least the claimed
second-order cost, up to an arbitrarily small decrease of its coefficient. -/
theorem expected_cost (hf : UnitDensity f f')
    {score : ∀ {n : ℕ}, ℕ → (Fin n → ℝ) → ℝ} (hs : MenuShare f f' (@score))
    {c : ℝ} (hc : 0 < c) (hc' : c < -share f f') :
    ∀ᶠ n : ℕ in atTop, ∀ pick : (Fin n → ℝ) → ℕ,
      (∀ᵐ X ∂sampleLaw f n, Wins (@score) X (pick X)) →
      Integrable (fun X => lossAt f (pick X) X) (sampleLaw f n) →
      unitRisk f n + c * unitGain f n ≤
        ∫ X, lossAt f (pick X) X ∂sampleLaw f n := by
  let d := (-share f f' - c) / 5
  have hd : 0 < d := by unfold d; linarith
  let q := 1+c
  have hq : 0 < q := by unfold q; positivity
  have H := (unrestricted_cost hf hs hd).and (loss_lower noise_facts hf hd)
  have ht := (hindsight_unit f f' hf).2.eventually_lt_const
    (show (1:ℝ) < 1 + d / (2*q) by exact lt_add_of_pos_right _ (by positivity))
  filter_upwards [ht, H.real_lt (show 0 < d / (2*(q+d)) by positivity),
    unitScale_pos hf.toUnitH1, unitRisk_near hf hd, eventually_ge_atTop 1]
    with n ht hb hγ hr hn pick hw hi
  let μ := sampleLaw f n
  have hμ : IsProbabilityMeasure μ := hf.toUnitH1.isProbability_sample n
  let γ := unitScale f f' n
  let Y := fun X => lossAt f (pick X) X - least f X
  let S := {X | (q+d)*γ ≤ Y X}
  have hY : 0 ≤ᵐ[μ] Y := by
    filter_upwards [hw] with X hX
    exact sub_nonneg.mpr (least_le f hX.1 X)
  have hbad : μ.real Sᶜ < d / (2*(q+d)) := by
    refine lt_of_le_of_lt ?_ hb
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    refine measure_mono_ae ?_
    filter_upwards [hw] with X hX hfail
    rintro ⟨hcost, k, hk, hlow⟩
    have hu := hcost (pick X) hX
    have hlow' := (least_le f hk X).trans hlow
    apply hfail
    change (q+d) * unitScale f f' n ≤ lossAt f (pick X) X - least f X
    unfold q d at *
    linarith [(abs_le.mp hr).1, mul_pos (show 0 < -share f f' - c by linarith) hγ]
  have hprob : 1 ≤ μ.real S + μ.real Sᶜ := by
    simpa using measureReal_union_le (μ := μ) S Sᶜ
  have hbound : q * unitGain f n ≤ (q+d)*γ * μ.real S := by
    have ha := (div_lt_iff₀ hγ).mp ht
    have hb' := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*(q+d))).mp hbad
    have hmul : q + d/2 ≤ (q+d)*μ.real S := by
      nlinarith [mul_le_mul_of_nonneg_left hprob (show 0 ≤ q+d by positivity)]
    calc
      _ ≤ q * ((1+d/(2*q))*γ) := mul_le_mul_of_nonneg_left ha.le hq.le
      _ = (q+d/2)*γ := by field_simp
      _ ≤ (q+d)*μ.real S*γ := mul_le_mul_of_nonneg_right hmul hγ.le
      _ = _ := by ring
  have hl := integrable_least hf.toUnitH1 hn
  have hreg := hbound.trans (mul_meas_ge_le_integral_of_nonneg hY (hi.sub hl) _)
  change q * unitGain f n ≤ ∫ X, lossAt f (pick X) X - least f X ∂sampleLaw f n at hreg
  rw [integral_sub hi hl] at hreg
  have e : unitGain f n = unitRisk f n - ∫ X, least f X ∂sampleLaw f n := rfl
  unfold q at hreg
  linarith

/-- The lower bound simultaneously for LSCV and the perfect rule,
with any measurable tie breaking giving integrable loss. -/
theorem both_costs (hf : UnitDensity f f') {c : ℝ} (hc : 0 < c)
    (hc' : c < 1 / √(1 + 3*slopeRatio f f')) :
    ∀ᶠ n : ℕ in atTop, ∀ pick : (Fin n → ℝ) → ℕ,
      ((∀ᵐ X ∂sampleLaw f n, Wins (@lscv) X (pick X)) ∨
       (∀ᵐ X ∂sampleLaw f n, Wins (fun {k} => @exactScore k f) X (pick X))) →
      Integrable (fun X => lossAt f (pick X) X) (sampleLaw f n) →
      unitRisk f n + c * unitGain f n ≤
        ∫ X, lossAt f (pick X) X ∂sampleLaw f n := by
  have h : c < -share f f' := by simpa [share, neg_div] using hc'
  filter_upwards [expected_cost hf (cv_menu hf) hc h,
    expected_cost hf (perfect_menu hf) hc h] with n cv perf pick hw hi
  exact hw.elim (fun w => cv pick w hi) (fun w => perf pick w hi)

end OracleCount.RegularSecond.AIC
