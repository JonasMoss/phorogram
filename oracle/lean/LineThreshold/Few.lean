module

public import LineThreshold.Window

/-! # A fixed multiple of n^{1/3} bins is not enough

Three adjacent windows carry almost all of the limit. The density is not constant on the middle one,
which gives a fixed gap for few bins. On the other two no histogram is better than the limit. The
least loss is close to its limit in probability, since it is not below it and its mean converges. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
open LineRisk HalfRisk SharpRisk
variable {p : ℝ → ℝ} {D : Set ℝ} {μ : Measure ℝ}

/-! ### Means and probabilities -/

/-- **Markov.** P holds with probability tending to one if it holds where V < 1, for variables V ≥ 0
with small means. -/
theorem likely_of_mean [IsProbabilityMeasure μ] {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, Integrable V (sampleLaw n μ) ∧
      ∫ X, V X ∂sampleLaw n μ ≤ δ ∧ ∀ᵐ X ∂sampleLaw n μ, 0 ≤ V X ∧ (V X < 1 → P n X)) :
    Likely μ P := by
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | h1
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h1, (ENNReal.ofReal_toReal h1).le⟩
  filter_upwards [h r hr0] with n ⟨V, h1, h2, h3⟩
  have : IsProbabilityMeasure (sampleLaw n μ) := by unfold sampleLaw; infer_instance
  have h4 := mul_meas_ge_le_integral_of_nonneg (h3.mono fun X hX => hX.1) h1 1
  rw [one_mul] at h4
  calc sampleLaw n μ {X | ¬ P n X} ≤ sampleLaw n μ {X | 1 ≤ V X} :=
        measure_mono_ae (h3.mono fun X hX hP => not_lt.mp fun h5 => hP (hX.2 h5))
    _ ≤ ENNReal.ofReal r := by
        rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr0.le]
        exact h4.trans h2
    _ ≤ δ := hr

theorem scale_mul {n : ℕ} (hn : 0 < n) (z : ℝ) :
    n * z = (n:ℝ)^(2/3:ℝ) * z * (n:ℝ)^(1/3:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_right_comm, ← Real.rpow_add hn']; norm_num

/-- Variables whose means converge to L, and that are not below L in probability, are not above L in
probability. -/
theorem likely_le [IsProbabilityMeasure μ] {Z : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h0 : ∀ n X, 0 ≤ Z n X) (hi : ∀ᶠ n : ℕ in atTop, Integrable (Z n) (sampleLaw n μ))
    (hlim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, Z n X ∂sampleLaw n μ) atTop (𝓝 L))
    (hlow : ∀ ε : ℝ, 0 < ε → Likely μ fun n X => (L-ε) * (n:ℝ)^(1/3:ℝ) ≤ n * Z n X)
    {ε : ℝ} (hε : 0 < ε) : Likely μ fun n X => n * Z n X ≤ (L+ε) * (n:ℝ)^(1/3:ℝ) := by
  refine likely_of_mean fun δ hδ => ?_
  have hη : 0 < ε*δ/3 := by positivity
  have h1 : Tendsto (fun n : ℕ => L * (sampleLaw n μ).real
      {X | ¬ (L-ε*δ/3) * (n:ℝ)^(1/3:ℝ) ≤ n * Z n X}) atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlow _ hη)).const_mul L
    rwa [ENNReal.toReal_zero, mul_zero] at this
  filter_upwards [hi, hlim.eventually_le_const (show L < L+ε*δ/3 by linarith),
    h1.eventually_le_const hη, eventually_gt_atTop 0] with n hi h2 h3 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have : IsProbabilityMeasure (sampleLaw n μ) := by unfold sampleLaw; infer_instance
  set A := toMeasurable (sampleLaw n μ) {X | ¬ (L-ε*δ/3) * (n:ℝ)^(1/3:ℝ) ≤ n * Z n X}
  have hA : (sampleLaw n μ).real A =
      (sampleLaw n μ).real {X | ¬ (L-ε*δ/3) * (n:ℝ)^(1/3:ℝ) ≤ n * Z n X} := by
    rw [Measure.real, measure_toMeasurable]; rfl
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hAi : Integrable (A.indicator fun _ => L) (sampleLaw n μ) :=
    (integrable_const L).indicator hAm
  have hG : Integrable (fun X => (n:ℝ)^(2/3:ℝ) * Z n X - (L-ε*δ/3)) (sampleLaw n μ) :=
    (hi.const_mul _).sub (integrable_const _)
  refine ⟨fun X => ((n:ℝ)^(2/3:ℝ) * Z n X - (L-ε*δ/3) + A.indicator (fun _ => L) X) / ε,
    (hG.add hAi).div_const _, ?_,
    Eventually.of_forall fun X => ⟨div_nonneg ?_ hε.le, fun h4 => ?_⟩⟩
  · rw [integral_div, integral_add hG hAi,
      integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, integral_indicator hAm, setIntegral_const, smul_eq_mul, hA,
      div_le_iff₀ hε]
    linarith
  · by_cases hX : X ∈ A
    · rw [indicator_of_mem hX]
      have : 0 ≤ (n:ℝ)^(2/3:ℝ) * Z n X := mul_nonneg (by positivity) (h0 n X)
      linarith
    · rw [indicator_of_notMem hX, add_zero, sub_nonneg]
      have h5 : ¬ ¬ (L-ε*δ/3) * (n:ℝ)^(1/3:ℝ) ≤ n * Z n X := fun h => hX (subset_toMeasurable _ _ h)
      rw [not_not, scale_mul hn] at h5
      exact le_of_mul_le_mul_right h5 ht
  · rw [div_lt_one hε] at h4
    rw [scale_mul hn]
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    have h5 : 0 ≤ A.indicator (fun _ => L) X := indicator_nonneg (fun _ _ => hL) X
    linarith

/-! ### The windows -/

theorem rate_nonneg (h : Setting D p) (x : ℝ) : 0 ≤ rate p x :=
  Real.rpow_nonneg (mul_nonneg (h.density.nonneg x) (abs_nonneg _)) _

/-- Two points with different positive values. -/
theorem Setting.exists_pair (h : Setting D p) :
    ∃ x y, x < y ∧ 0 < p x ∧ 0 < p y ∧ p y ≠ p x := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
    by_contra! h0
    have h1 : p = 0 := funext fun x => le_antisymm (h0 x) (h.density.nonneg x)
    have h2 := h.density.total
    rw [h1] at h2
    simp at h2
  obtain ⟨y, hy, hxy⟩ : ∃ y, x < y ∧ p y ≤ p x/2 := by
    by_contra! h0
    have h1 : IntegrableOn (fun _ => p x/2) (Ioi x) :=
      h.density.integrable.integrableOn.mono' aestronglyMeasurable_const
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => by
          rw [Real.norm_of_nonneg (by linarith)]; exact (h0 y hy).le))
    rw [integrableOn_const_iff eNorm_ne_top] at h1
    rcases h1 with h1 | h1
    · rw [eNorm_eq_zero] at h1; linarith
    · simp at h1
  obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc' hy.le (h.cont (h.pos x hx) hy.le)
    (show p x/2 ∈ Icc (p y) (p x) from ⟨hxy, by linarith⟩)
  refine ⟨x, z, lt_of_le_of_ne hz.1 fun h1 => ?_, hx, by linarith, by linarith⟩
  rw [← h1] at hpz; linarith

/-- A window that contains [x,y] and almost all of the integral. The density is positive at its left
end, also if it has zeros to the left of x. -/
theorem Setting.exists_cover (h : Setting D p) {x y : ℝ} (hx : 0 < p x) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v, u ≤ x ∧ y ≤ v ∧ 0 < p u ∧ (∫ t, rate p t) - ε ≤ ∫ t in u..v, rate p t := by
  have hi := h.rate_int
  have hii (a b : ℝ) : IntervalIntegrable (rate p) volume a b := hi.intervalIntegrable
  have hright : Tendsto (fun v => ∫ t in x..v, rate p t) atTop (𝓝 (∫ t in Ioi x, rate p t)) :=
    intervalIntegral_tendsto_integral_Ioi x hi.integrableOn tendsto_id
  have hleft : Tendsto (fun u => ∫ t in u..x, rate p t) atBot (𝓝 (∫ t in Iic x, rate p t)) :=
    intervalIntegral_tendsto_integral_Iic x hi.integrableOn tendsto_id
  have hsum : (∫ t in Iic x, rate p t) + ∫ t in Ioi x, rate p t = ∫ t, rate p t :=
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn
  set I := ∫ t in Iic x, rate p t
  obtain ⟨v, hv, hyv⟩ := ((hright.eventually_const_le (sub_lt_self _ (half_pos hε))).and
    (eventually_ge_atTop y)).exists
  suffices hu : ∃ u ≤ x, 0 < p u ∧ I - ε/2 ≤ ∫ t in u..x, rate p t by
    obtain ⟨u, hux, hpu, hu⟩ := hu
    refine ⟨u, v, hux, hyv, hpu, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii u x) (hii x v)]
    linarith
  by_contra! hno
  have h1 : 0 < I - ε/2 := by simpa using hno x le_rfl hx
  obtain ⟨m, hm, hmx⟩ := ((hleft.eventually_const_le (show I - ε/4 < I by linarith)).and
    (eventually_le_atBot x)).exists
  have hcont : ContinuousOn (fun u => ∫ t in u..x, rate p t) (Icc m x) := by
    have h2 : (fun u => ∫ t in u..x, rate p t) = fun u => -∫ t in x..u, rate p t :=
      funext fun u => intervalIntegral.integral_symm _ _
    rw [h2]
    exact (intervalIntegral.continuous_primitive hii x).neg.continuousOn
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' hmx hcont
    (show I - ε/4 ∈ Icc (∫ t in x..x, rate p t) (∫ t in m..x, rate p t) from
      ⟨by rw [intervalIntegral.integral_same]; linarith, hm⟩)
  -- p vanishes to the left of u
  have h2 (t : ℝ) (ht : t ≤ u) : rate p t = 0 := by
    by_cases hpt : 0 < p t
    · have h3 := hno t (ht.trans hu.2) hpt
      have h4 := intervalIntegral.integral_mono_interval ht hu.2 le_rfl
        (Eventually.of_forall (rate_nonneg h)) (hii t x)
      simp only at hu'
      linarith
    · have h3 : p t = 0 := le_antisymm (not_lt.mp hpt) (h.density.nonneg t)
      rw [rate, h3, zero_mul, Real.zero_rpow (by norm_num)]
  have h3 : I ≤ I - ε/4 := by
    refine le_of_tendsto hleft ?_
    filter_upwards [eventually_le_atBot u] with s hs
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii s u) (hii u x),
      intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_,
      intervalIntegral.integral_zero, zero_add]
    · exact hu'.le
    · rw [uIcc_of_le hs] at ht; exact h2 t ht.2
  linarith

/-- The loss is at least the integral over a window. -/
theorem window_le_loss (h : Setting D p) {n : ℕ} (X : Fin n → ℝ) (B : Bins) {u v : ℝ}
    (huv : u ≤ v) : ∫ x in u..v, (histogram X B x - p x)^2 ≤ lineLoss p X B :=
  interval_le_integral (loss_integrable h.density X B) (fun _ => sq_nonneg _) huv

/-- The lower bound also holds for an interval of length zero. -/
theorem window_lower' (h : Setting D p) {u v : ℝ} (hu : 0 < p u) (huv : u ≤ v) {ε : ℝ}
    (hε : 0 < ε) : Likely (tailLaw p) fun n X => ∀ B, LineFit X B →
      (sharpC * (∫ x in u..v, rate p x) - ε) * (n:ℝ)^(1/3:ℝ) ≤
        n * ∫ x in u..v, (histogram X B x - p x)^2 := by
  rcases huv.eq_or_lt with rfl | huv
  · refine Likely.of_ae (Eventually.of_forall fun n => Eventually.of_forall fun X B _ => ?_)
    have : 0 ≤ ε * (n:ℝ)^(1/3:ℝ) := by positivity
    simp only [intervalIntegral.integral_same]
    linarith
  · exact window_lower h hu huv hε

/-! ### The theorem -/

/-- **No histogram is better than the limit** of the oracle risk, up to ε. -/
theorem Setting.loss_lower (h : Setting D p) {ε : ℝ} (hε : 0 < ε) :
    Likely (tailLaw p) fun n X => ∀ B, LineFit X B →
      (sharpC * (∫ x, rate p x) - ε) * (n:ℝ)^(1/3:ℝ) ≤ n * lineLoss p X B := by
  obtain ⟨x, y, hxy, hx, hy, hne⟩ := h.exists_pair
  have hc := sharpC_pos
  obtain ⟨u, v, hux, hyv, hu, huv⟩ := h.exists_cover (y := y) hx
    (show 0 < ε/(2*sharpC) by positivity)
  refine (window_lower' h hu (hux.trans (hxy.le.trans hyv)) (half_pos hε)).mono
    (Eventually.of_forall fun n X hX B hB => (le_trans ?_ (hX B hB)).trans
      (mul_le_mul_of_nonneg_left (window_le_loss h X B (hux.trans (hxy.le.trans hyv)))
        n.cast_nonneg))
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left huv hc.le
  have h2 : sharpC * (ε/(2*sharpC)) = ε/2 := by field_simp
  linarith

/-- **Few bins stay above the limit** by a fixed amount. -/
theorem Setting.loss_few (h : Setting D p) (l : ℝ) : ∃ e : ℝ, 0 < e ∧
    Likely (tailLaw p) fun n X => ∀ B, LineFit X B → (B.card:ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      (sharpC * (∫ x, rate p x) + e) * (n:ℝ)^(1/3:ℝ) ≤ n * lineLoss p X B := by
  obtain ⟨x, y, hxy, hx, hy, hne⟩ := h.exists_pair
  have hc := sharpC_pos
  obtain ⟨e, he, hgap⟩ := window_gap h hx hxy ⟨y, ⟨hxy.le, le_rfl⟩, hne⟩ l
  obtain ⟨u, v, hux, hyv, hu, huv⟩ := h.exists_cover (y := y) hx
    (show 0 < e/(4*sharpC) by positivity)
  have he8 : 0 < e/8 := by positivity
  refine ⟨e/2, half_pos he, ((window_lower' h hu hux he8).and (hgap.and
    (window_lower' h hy hyv he8))).mono (Eventually.of_forall fun n X ⟨h1, h2, h3⟩ B hB hl => ?_)⟩
  have hi := h.rate_int
  have hj := loss_integrable h.density X B
  have h4 := window_le_loss h X B (hux.trans (hxy.le.trans hyv))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hj.intervalIntegrable (a := u) (b := x))
    hj.intervalIntegrable, ← intervalIntegral.integral_add_adjacent_intervals
      (hj.intervalIntegrable (a := x) (b := y)) hj.intervalIntegrable] at h4
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := u) (b := x))
    hi.intervalIntegrable, ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := x) (b := y)) hi.intervalIntegrable] at huv
  have h5 := mul_le_mul_of_nonneg_left h4 n.cast_nonneg (α := ℝ)
  have h6 := mul_le_mul_of_nonneg_left huv hc.le
  have h7 : sharpC * (e/(4*sharpC)) = e/4 := by field_simp
  have h8 : sharpC * (∫ x, rate p x) + e/2 ≤ sharpC * ((∫ t in u..x, rate p t) +
      ((∫ t in x..y, rate p t) + ∫ t in y..v, rate p t)) + 3*e/4 := by linarith
  have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ (n:ℝ)^(1/3:ℝ) by positivity)
  linarith [h1 B hB, h2 B hB hl, h3 B hB]

/-- The least loss is not below its limit. -/
theorem Setting.best_lower (h : Setting D p) {ε : ℝ} (hε : 0 < ε) :
    Likely (tailLaw p) fun n X =>
      (sharpC * (∫ x, rate p x) - ε) * (n:ℝ)^(1/3:ℝ) ≤ n * lineKnotLoss p X D := by
  refine ((h.loss_lower hε).and (Likely.of_ae (Eventually.of_forall h.fits))).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h1, B, hB, hBD⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : Nonempty {C : Bins // LineFit X C ∧ KnotsIn D C} := ⟨⟨B, hB, hBD⟩⟩
  rw [mul_comm (n:ℝ), ← div_le_iff₀ hn']
  refine le_ciInf fun C => ?_
  rw [div_le_iff₀ hn', mul_comm _ (n:ℝ)]
  exact h1 C.1 C.2.1

theorem best_nonneg (p : ℝ → ℝ) (D : Set ℝ) {n : ℕ} (X : Fin n → ℝ) : 0 ≤ lineKnotLoss p X D :=
  Real.iInf_nonneg fun _ => lineLoss_nonneg _ _ _

/-- The least loss is not above its limit. -/
theorem Setting.best_upper (h : Setting D p) {ε : ℝ} (hε : 0 < ε) :
    Likely (tailLaw p) fun n X =>
      n * lineKnotLoss p X D ≤ (sharpC * (∫ x, rate p x) + ε) * (n:ℝ)^(1/3:ℝ) := by
  have := h.density.prob
  exact likely_le h.rate_pos.le (fun _ X => best_nonneg p D X) h.best_int h.best_lim
    (fun _ hε => h.best_lower hε) hε

/-- **A fixed multiple of n^{1/3} bins is not enough.** -/
theorem Setting.not_enough (h : Setting D p) (l : ℝ) : ∃ η : ℝ, 0 < η ∧
    Likely (tailLaw p) fun n X => ∀ B, LineFit X B → (B.card:ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      (1+η) * lineKnotLoss p X D ≤ lineLoss p X B := by
  obtain ⟨e, he, h1⟩ := h.loss_few l
  have hL := h.rate_pos
  set L := sharpC * ∫ x, rate p x
  refine ⟨e/2/(L+e/2), by positivity, (h1.and (h.best_upper (half_pos he))).mono ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h2, h3⟩ B hB hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine le_of_mul_le_mul_left ?_ hn'
  calc n * ((1+e/2/(L+e/2)) * lineKnotLoss p X D) =
        (1+e/2/(L+e/2)) * (n * lineKnotLoss p X D) := by ring
    _ ≤ (1+e/2/(L+e/2)) * ((L+e/2) * (n:ℝ)^(1/3:ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (L+e) * (n:ℝ)^(1/3:ℝ) := by field_simp; ring
    _ ≤ _ := h2 B hB hl

end OracleCount.LineThreshold
