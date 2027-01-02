module

public import RegularSecond.Formula.Prob

/-! # One formula for the value of hindsight, for every nonuniform density in H¹[0,1]

`formula_unit` is Goal 3 and `limit_points_mem` the first half of Goal 4. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

namespace Formula

/-- **The formula in mean**, in units of the loss. -/
theorem value_mean (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∫ X, |unitRisk f n - leastLoss f X - formulaValue f f' n * unitScale f f' n| ∂sampleLaw f n ≤
      ε * unitScale f f' n := by
  obtain ⟨C, hC, hfl⟩ := loss_floor hf
  set e := min 1 (ε / (7 + C))
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : (7 + C) * e ≤ ε := by
    calc _ ≤ (7 + C) * (ε / (7 + C)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  filter_upwards [hfl, value_upper hf he, value_lower hf he he1, good_point hf he (by linarith) he,
    scale_facts hf 1, value_facts hf one_pos, unitRisk_two hf,
    crude_small hf (2 * C) (by positivity) he]
    with n h1 h2 h3 ⟨m, hm, hr, hD⟩ ⟨hn, hb1, _, _, hγ, _⟩ ⟨_, _, h4, h5⟩ h6 h7
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have := hf.isProbability_sample n
  have hne : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
  have hΦ : formulaValue f f' n ≤ 3 := by
    have : 2 / √3 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ √3 := one_le_sqrt.mpr (by norm_num)
      linarith
    linarith
  set P := sampleLaw f n
  set γ := unitScale f f' n
  set U := unitRisk f n
  set Φ := formulaValue f f' n
  have hLm : Measurable fun X : Fin n → ℝ => leastLoss f X := measurable_least hf n
  have hL0 (X : Fin n → ℝ) : 0 ≤ leastLoss f X := least_nonneg f X
  have hLe (X : Fin n → ℝ) : leastLoss f X ≤ lossAt f m X := least_le f hm X
  have hli := integrable_lossAt hf hm hn
  have hU0 : 0 ≤ U := unitRisk_nonneg f n
  have hΦγ : 0 ≤ Φ * γ := by positivity
  let p (X : Fin n → ℝ) : ℝ := max (U - leastLoss f X - Φ * γ) 0
  have hp : Measurable p := ((measurable_const.sub hLm).sub measurable_const).max measurable_const
  have key := mean_le (P := P) hp (a := e * γ) (C := C * γ) (B := U)
    (fun X => le_max_right _ _) (fun X => max_le (by linarith [hL0 X]) hU0)
    (by positivity) (by positivity)
  have p1 : P.real {X | e * γ < p X} ≤ e := by
    refine ENNReal.toReal_le_of_le_ofReal he.le (le_trans (measure_mono fun X h => ?_) h2)
    have h : e * γ < p X := h
    have h8 : e * γ < U - leastLoss f X - Φ * γ := by
      rcases lt_max_iff.mp h with h | h
      · exact h
      · exact absurd h (not_lt.mpr (by positivity))
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt
      (show ⨅ m : {m : ℕ // 0 < m}, lossAt f m X < U - (Φ + e) * γ by
        change leastLoss f X < _; linarith)
    exact ⟨k, k.2, hk⟩
  have p2 : P.real {X | C * γ < p X} ≤ C / n := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono ?_) h1)
    intro X h hc
    have h : C * γ < p X := h
    have h8 : C * γ < U - leastLoss f X - Φ * γ := by
      rcases lt_max_iff.mp h with h | h
      · exact h
      · exact absurd h (not_lt.mpr (by positivity))
    have : U - C * γ ≤ leastLoss f X := le_least hc.2.1
    linarith
  -- the other half: one number of bins and the lower bound in probability
  let bad : Set (Fin n → ℝ) := {X | U - (Φ - e) * γ < leastLoss f X}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const hLm
  have p3 : P.real bad ≤ e := by
    refine ENNReal.toReal_le_of_le_ofReal he.le (le_trans (measure_mono fun X h => ?_) h3)
    intro j hj
    exact lt_of_lt_of_le h (least_le f hj X)
  have i1 : Integrable (bad.indicator fun _ => 3 * γ) P := (integrable_const _).indicator hbad
  have i2 : Integrable (fun X => |lossAt f m X - riskAt f n m|) P :=
    (hli.sub (integrable_const _)).abs
  have i3 : Integrable p P := Integrable.of_bound hp.aestronglyMeasurable U
    (.of_forall fun X => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hL0 X]) hU0)
  have hpt (X : Fin n → ℝ) : |U - leastLoss f X - Φ * γ| ≤
      p X + (e * γ + bad.indicator (fun _ => 3 * γ) X + |lossAt f m X - riskAt f n m|) := by
    have a0 := abs_nonneg (lossAt f m X - riskAt f n m)
    have a1 := le_abs_self (lossAt f m X - riskAt f n m)
    have a2 := le_max_left (U - leastLoss f X - Φ * γ) 0
    have a3 := le_max_right (U - leastLoss f X - Φ * γ) 0
    have a4 : 0 < e * γ := by positivity
    have a5 : Φ * γ ≤ 3 * γ := by gcongr
    have a6 := hLe X
    change _ ≤ max (U - leastLoss f X - Φ * γ) 0 + _
    by_cases hX : X ∈ bad
    · rw [indicator_of_mem hX, abs_le]; constructor <;> linarith
    · rw [indicator_of_notMem hX, abs_le]
      have : leastLoss f X ≤ U - (Φ - e) * γ := not_lt.mp hX
      constructor <;> linarith
  have i4 : Integrable (fun X => e * γ + bad.indicator (fun _ => 3 * γ) X) P :=
    (integrable_const _).add i1
  have hint : ∫ X, |U - leastLoss f X - Φ * γ| ∂P ≤ ∫ X, p X ∂P +
      (e * γ + 3 * γ * P.real bad + ∫ X, |lossAt f m X - riskAt f n m| ∂P) := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (i3.add (i4.add i2)) (.of_forall hpt)).trans (le_of_eq ?_)
    have j1 := integral_add i3 (i4.add i2)
    have j2 := integral_add i4 i2
    have j3 := integral_add (integrable_const (μ := P) (e * γ)) i1
    simp only [Pi.add_apply] at j1 j2 j3 ⊢
    rw [j1, j2, j3, integral_indicator hbad]
    simp [mul_comm]
  have q1 : C * γ * P.real {X | e * γ < p X} ≤ C * γ * e := by gcongr
  have q2 : U * P.real {X | C * γ < p X} ≤ e * γ := by
    refine le_trans ?_ h7
    calc _ ≤ 2 * (bestCount f' n / n) * (C / n) := by gcongr
      _ = _ := by ring
  have q3 : 3 * γ * P.real bad ≤ 3 * γ * e := by gcongr
  have q4 := mul_le_mul_of_nonneg_right he2 hγ.le
  linarith

/-- The formula, in mean and in units of γ_n. -/
theorem value_tendsto (hf : UnitH1 f f') : Tendsto (fun n : ℕ =>
    ∫ X, |(unitRisk f n - leastLoss f X) / unitScale f f' n - formulaValue f f' n| ∂sampleLaw f n)
    atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [value_mean hf (half_pos hε), unitScale_pos hf] with n h1 hγ
  have e (X : Fin n → ℝ) : |(unitRisk f n - leastLoss f X) / unitScale f f' n
      - formulaValue f f' n| = (unitScale f f' n)⁻¹ *
        |unitRisk f n - leastLoss f X - formulaValue f f' n * unitScale f f' n| := by
    rw [← abs_of_pos (inv_pos.mpr hγ), ← abs_mul]
    congr 1; field_simp
  simp_rw [e]
  rw [integral_const_mul, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_pos.mpr hγ).le
    (integral_nonneg fun _ => abs_nonneg _)), inv_mul_lt_iff₀ hγ]
  have : 0 < ε * unitScale f f' n := by positivity
  linarith

/-- The formula for the expected gain. -/
theorem gain_tendsto (hf : UnitH1 f f') : Tendsto (fun n : ℕ =>
    unitGain f n / unitScale f f' n - formulaValue f f' n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (value_tendsto hf)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := hf.isProbability_sample n
  have hi : Integrable (fun X : Fin n → ℝ => leastLoss f X) (sampleLaw f n) := integrable_least hf hn
  have h : ∫ X, ((unitRisk f n - leastLoss f X) / unitScale f f' n - formulaValue f f' n)
      ∂sampleLaw f n = unitGain f n / unitScale f f' n - formulaValue f f' n := by
    rw [integral_sub (f := fun X => (unitRisk f n - leastLoss f X) / unitScale f f' n)
      (((integrable_const _).sub hi).div_const _) (integrable_const _), integral_div, integral_sub (integrable_const _) hi]
    simp [unitGain, leastLoss]
  rw [← h]
  exact norm_integral_le_integral_norm _

/-- **Upper half of Goal 4.** All limit points of the gain in units of γ_n lie in [0,2/√3]. -/
theorem limit_points_mem (hf : UnitH1 f f') {c : ℝ} (hc : MapClusterPt c atTop
    fun n => unitGain f n / unitScale f f' n) : c ∈ Icc 0 (2 / √3) := by
  have key (ε : ℝ) (hε : 0 < ε) : c ∈ Icc (-ε) (2 / √3 + ε) := by
    have h := Metric.tendsto_nhds.mp (gain_tendsto hf) (ε / 2) (half_pos hε)
    refine isClosed_Icc.closure_subset (mem_closure_iff_nhds.mpr fun s hs => ?_)
    obtain ⟨n, h0, h1, _, _, h2, h3⟩ := ((mapClusterPt_iff_frequently.mp hc s hs).and_eventually
      (h.and (value_facts hf (half_pos hε)))).exists
    refine ⟨_, h0, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt] at h1
    constructor <;> linarith
  exact ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(key ε hε).1],
    le_of_forall_pos_le_add fun ε hε => (key ε hε).2⟩

end Formula

/-- **Goal 3.** -/
theorem formula_unit : FormulaUnit := fun _ _ hf =>
  ⟨fun _ hn => integrable_least hf hn, (Formula.value_facts hf one_pos).mono fun _ h => h.1,
    Formula.value_tendsto hf, Formula.gain_tendsto hf⟩

end OracleCount.RegularSecond
