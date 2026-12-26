module

public import RegularSecond.Gap.Gauss
public import RegularSecond.Formula.Localize

/-! # The best and the second best number of bins are near m₀ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Noise Formula

variable {f f' : ℝ → ℝ}

/-- $\gamma_n$ and the gap scale are small compared with $m_0/n$. -/
theorem scales_small (hf : UnitH1 f f') {κ : ℝ} (hκ : 0 < κ) (ε : ℝ) : ∀ᶠ n : ℕ in atTop,
    2 * unitScale f f' n + ε * gapScale f' n < κ * (bestCount f' n / n) := by
  have hl := l2_pos hf
  set κ₀ := κ / (8 * l2 f) with hκ₀
  have hκ0 : 0 < κ₀ := by positivity
  have h1 := ((isLittleO_log_id_atTop.def (c := κ₀ ^ 2) (by positivity))).filter_mono
    (best_tendsto hf)
  rw [eventually_map] at h1
  filter_upwards [h1, (best_tendsto hf).eventually_ge_atTop (1 + (4 * |ε| / κ) ^ 2),
    eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n h1 h2 hn hL
  simp only [Function.comp] at hL
  rw [unitScale, gapScale]
  change 2 * (l2 f * √(bestCount f' n * log (bestCount f' n)) / n) + _ < _
  set b := bestCount f' n
  have hb : 1 ≤ b := by linarith [sq_nonneg (4 * |ε| / κ)]
  have hb0 : 0 < b := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [id, norm_of_nonneg (log_nonneg hb), norm_of_nonneg hb0.le] at h1
  have e1 : √(b * log b) ≤ κ₀ * b := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ b * (κ₀ ^ 2 * b) := by gcongr
      _ = _ := by ring
  have e2 : 2 * (l2 f * √(b * log b) / n) ≤ κ / 4 * (b / n) := by
    calc _ ≤ 2 * (l2 f * (κ₀ * b) / n) := by gcongr
      _ = _ := by rw [hκ₀]; field_simp; norm_num
  have e3 : ε * (√b / (n * √(log n))) ≤ κ / 4 * (b / n) := by
    have h4 : 4 * |ε| / κ ≤ √b := le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hκ] at h4
    have h5 : 1 ≤ √(log (n:ℝ)) := one_le_sqrt.2 hL
    calc _ ≤ |ε| * (√b / (n * √(log n))) := by gcongr; exact le_abs_self ε
      _ ≤ |ε| * (√b / (n * 1)) := by gcongr
      _ = (|ε| * √b) / n := by ring
      _ ≤ (κ / 4 * (√b * √b)) / n :=
          div_le_div_of_nonneg_right (by nlinarith [sqrt_nonneg b]) hn0.le
      _ = _ := by rw [mul_self_sqrt hb0.le]; ring
  have e4 : 0 < κ * (b / n) := by positivity
  linarith

/-- The event of the goal: m is best, and k has at most θ more loss. -/
def Second {n : ℕ} (f : ℝ → ℝ) (θ : ℝ) (X : Fin n → ℝ) (m k : ℕ) : Prop :=
  0 < m ∧ 0 < k ∧ m ≠ k ∧ (∀ j, 0 < j → lossAt f m X ≤ lossAt f j X) ∧
    lossAt f k X ≤ lossAt f m X + θ

/-- **Localization.** Off an event of small probability both are close to m₀. -/
theorem second_close (hf : UnitH1 f f') {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (ε : ℝ) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ (Inside X ∧ ∀ m k,
      Second f (ε * gapScale f' n) X m k → Close f' δ n m ∧ Close f' δ n k)}) atTop (𝓝 0) := by
  obtain ⟨c1, hc1, hr⟩ := risk_gap hf δ hδ
  obtain ⟨c2, hc2, C, hC, hloss⟩ := loss_gap hf δ hδ
  have hb := best_tendsto hf
  have hscale : ∀ᶠ n : ℕ in atTop, 0 < unitScale f f' n := unitScale_pos hf
  have hex : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ Close f' δ n m ∧
      riskAt f n m ≤ unitRisk f n + unitScale f f' n := by
    filter_upwards [hr, hscale, scales_small hf hc1 0, hb.eventually_ge_atTop 1,
      eventually_ge_atTop 1] with n hr hs hsm hb hn
    have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
    obtain ⟨⟨m, hm⟩, h⟩ := exists_lt_of_ciInf_lt
      (show unitRisk f n < unitRisk f n + unitScale f f' n by linarith)
    refine ⟨m, hm, ?_, h.le⟩
    by_contra hfar
    have h1 := hr m hm (not_le.1 hfar)
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : c1 * (bestCount f' n / n) ≤ c1 * ((m + bestCount f' n) / n) := by
      gcongr; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
    have h3 : riskAt f n m < unitRisk f n + unitScale f f' n := h
    linarith
  obtain ⟨ms, hms⟩ := hex.choice
  have havg := avg_small (I := fun n => {ms n}) hf lossWeights_far 0 (by
    filter_upwards [hms, hb.eventually_ge_atTop 1] with n h hb
    refine ⟨Finset.singleton_nonempty _, fun m hm => ?_⟩
    rw [Finset.mem_singleton.mp hm]
    exact h.2.1.trans (by nlinarith)) one_pos
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one, one_mul,
    form_eq_noise] at havg
  have hlim := (tendsto_measure_of_le (P := fun n => sampleLaw f n)
    (tendsto_const_div_atTop_nhds_zero_nat C) hloss).add havg
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hms, hscale, scales_small hf hc2 ε, scales_small hf hc2 0,
    hb.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hms hs hsm hsm0 hb hn
  refine (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hno hX
  obtain ⟨⟨hin, hfar⟩, hnoise⟩ := hno
  refine hX ⟨hin, fun m k ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  obtain ⟨s1, s2, s3⟩ := hms
  have h6 := h4 _ s1
  rw [lossAt_eq_noise hf s1 hn hin] at h6
  have h7 := (abs_le.1 hnoise).2
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have low (j : ℕ) (hj : 0 < j) (h : ¬ Close f' δ n j) :
      unitRisk f n + c2 * (bestCount f' n / n) ≤ lossAt f j X := by
    refine le_trans ?_ (hfar j hj (not_le.1 h))
    gcongr; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  constructor <;> by_contra h
  · linarith [low m h1 h]
  · linarith [low k h2 h]

end OracleCount.RegularSecond.Gap
