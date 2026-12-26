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

/-- A single deterministic count near m₀ has a deviation smaller than a
fixed fraction of m₀/n, except on an event of probability O(1/n).
The constant in the probability bound is uniform in that count. -/
theorem reference_rate (hf : UnitH1 f f') {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m:ℝ) - bestCount f' n| ≤ bestCount f' n / 2 →
      sampleLaw f n {X | κ * (bestCount f' n / n) < |Formula.noise f m X|} ≤
        ENNReal.ofReal (C / n) := by
  obtain ⟨C,hC,M,htr⟩ := noise_transfer hf
  obtain ⟨U,hU,htail⟩ := frame_tail hf lossWeights_far 0
  obtain ⟨B,hB,hsz⟩ := near_size hf
  refine ⟨C + 2 * exp 1, by positivity, ?_⟩
  filter_upwards [htr, Noise.near_menu hf, hsz, eventually_ge_atTop 1,
    (best_tendsto hf).eventually_ge_atTop 1,
    log_le_best hf 5 (2 / κ) one_pos,
    log_le_best hf 1 (2 * U * √B / κ) (p := 1/2) (by norm_num)]
    with n ⟨hM, _, hd, ht⟩ hnear hsz hn hb hc hv m hm
  have hm' := hnear m hm
  have hp := (mem_menuF.mp hm').1.1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ log (n:ℝ) := log_natCast_nonneg n
  set b := bestCount f' n
  have hb' : 0 < b := by linarith
  rw [rpow_one,div_mul_eq_mul_div,div_le_iff₀ hκ] at hc
  rw [pow_one,← sqrt_eq_rpow,div_mul_eq_mul_div,div_le_iff₀ hκ] at hv
  have h1 : log n ^ 5 / n ≤ κ/2 * (b/n) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have h2 : log n * (U * √(vSize n m)) ≤ κ/2 * (b/n) := by
    calc _ ≤ log n * (U * √(B * (b / n^2))) := by gcongr; exact hsz m hm
      _ = (2*U*√B*log n) * √b / (2*n) := by
        rw [sqrt_mul hB.le, sqrt_div hb'.le, sqrt_sq hn'.le]
        ring
      _ ≤ (√b*κ) * √b / (2*n) := by gcongr
      _ = _ := by rw [mul_right_comm, mul_self_sqrt hb'.le]; ring
  have tr := ht {z | κ * (b/n) < |z m|} {z | κ/2 * (b/n) < |z m|}
    (measurableSet_lt measurable_const (measurable_pi_apply m).abs)
    (measurableSet_lt measurable_const (measurable_pi_apply m).abs)
    (fun z z' h hz => by
      simp only [mem_ofPred_eq] at hz ⊢
      linarith [abs_sub_abs_le_abs_sub (z m) (z' m), h m hm'])
  rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine tr.trans (add_le_add le_rfl ?_)
  rw [← ofReal_measureReal]
  have htail' := htail hn hp hM (hd m hm') (log n)
  rw [frB_zero,exp_sub,exp_log hn',← mul_div_assoc] at htail'
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun w hw => ?_).trans htail')
  change _ < |gNoise f n (M n) w m| at hw
  rw [gNoise, ite_eq_left hm'] at hw
  exact h2.trans hw.le

/-- **Localization.** Off an event of probability O(1/n) both are close to m₀. -/
theorem second_close_rate (hf : UnitH1 f f') {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (ε : ℝ) :
    ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ (Inside X ∧ ∀ m k,
      Second f (ε * gapScale f' n) X m k → Close f' δ n m ∧ Close f' δ n k)} ≤
      ENNReal.ofReal (K / n) := by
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
  obtain ⟨K, hK, href⟩ := reference_rate hf (half_pos hc2)
  refine ⟨C + K, by positivity, ?_⟩
  filter_upwards [hex, hloss, href, hscale, scales_small hf (half_pos hc2) ε,
    scales_small hf (half_pos hc2) 0, hb.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n ⟨m₀,s1,s2,s3⟩ hloss href hs hsm hsm0 hb hn
  have havg := href m₀ (s2.trans (by nlinarith))
  rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono fun X hX => ?_) ((measure_union_le _ _).trans
    (add_le_add hloss havg))
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hno hX
  obtain ⟨⟨hin, hfar⟩, hnoise⟩ := hno
  refine hX ⟨hin, fun m k ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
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

/-- **Localization.** Off an event of small probability both are close to m₀. -/
theorem second_close (hf : UnitH1 f f') {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (ε : ℝ) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ (Inside X ∧ ∀ m k,
      Second f (ε * gapScale f' n) X m k → Close f' δ n m ∧ Close f' δ n k)}) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := second_close_rate hf hδ hδ1 ε
  exact tendsto_measure_of_le (P := fun n => sampleLaw f n)
    (tendsto_const_div_atTop_nhds_zero_nat C) h

end OracleCount.RegularSecond.Gap
