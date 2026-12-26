module

public import RegularSecond.Formula.Localize
public import RegularSecond.Formula.Value
public import RegularSecond.Formula.Upper
public import RegularSecond.Select.Least

/-! # A crude bound off an event of probability O(1/n), and the loss at one number of bins

The loss has the mean `riskAt` exactly, so the mean of |D_m| is twice the mean of D_m⁻. No second
moment is needed. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- Means of bounded functions from two tail bounds. -/
theorem mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg : Measurable g) {a C B : ℝ} (h0 : ∀ x, 0 ≤ g x) (hB : ∀ x, g x ≤ B) (ha : 0 ≤ a)
    (hC : 0 ≤ C) :
    ∫ x, g x ∂P ≤ a + C * P.real {x | a < g x} + B * P.real {x | C < g x} := by
  have m1 : MeasurableSet {x | a < g x} := measurableSet_lt measurable_const hg
  have m2 : MeasurableSet {x | C < g x} := measurableSet_lt measurable_const hg
  have i1 : Integrable ({x | a < g x}.indicator fun _ => C) P := (integrable_const C).indicator m1
  have i2 : Integrable ({x | C < g x}.indicator fun _ => B) P := (integrable_const B).indicator m2
  have hig : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable B
    (.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hB x)
  have h : ∫ x, g x ∂P ≤ ∫ x, (a + {x | a < g x}.indicator (fun _ => C) x +
      {x | C < g x}.indicator (fun _ => B) x) ∂P := by
    refine integral_mono hig (((integrable_const a).add i1).add i2) fun x => ?_
    simp only [indicator_apply, mem_ofPred_eq]
    have := h0 x
    have := hB x
    split_ifs <;> linarith
  refine h.trans (le_of_eq ?_)
  rw [integral_add (f := fun x => a + {x | a < g x}.indicator (fun _ => C) x)
    ((integrable_const a).add i1) i2, integral_add (integrable_const a) i1,
    integral_indicator m1, integral_indicator m2]
  simp [mul_comm]

/-- No loss is less than the least risk by more than a multiple of γ_n, off probability O(1/n). -/
theorem loss_floor (hf : UnitH1 f f') : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ¬ (Inside X ∧ (∀ m : ℕ, 0 < m → unitRisk f n - C * unitScale f f' n ≤
      lossAt f m X) ∧ ∀ m ∈ win f' 2 n, riskAt f n m - C * unitScale f f' n ≤ lossAt f m X)} ≤
      ENNReal.ofReal (C / n) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hl := Noise.l2_pos hf
  obtain ⟨C₁, hC₁, h1⟩ := noise_below hf (show (0:ℝ) < 1 / 2 by norm_num) one_pos
  obtain ⟨c, hc, C₂, hC₂, h2⟩ := loss_gap hf (1 / 2) (by norm_num)
  set C := max (C₁ + C₂) (3 * C₁ / Noise.l2 f)
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h1, h2, scale_facts hf (slopeEnergy f' + 1), Noise.log_best hf]
    with n h1 h2 ⟨hn, hb1, hbA, _, hγ, _⟩ hlog
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcube := bestCount_cube hA n
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have hbn : 3 / 2 * b ≤ n := by
    have : slopeEnergy f' * b ≤ slopeEnergy f' * (n / 6) := by
      calc _ ≤ b ^ 2 * b := by gcongr; nlinarith
        _ = _ := by linarith [show b ^ 2 * b = b ^ 3 by ring]
    have := le_of_mul_le_mul_left this hA
    linarith
  have hroot (m : ℕ) (hm : (m:ℝ) ≤ 3 / 2 * b) :
      C₁ * √(m * log n) / n ≤ C * unitScale f f' n := by
    have h3 : √(m * log n) ≤ 3 * √(b * log b) := by
      rw [show (3:ℝ) = √(3 ^ 2) from (sqrt_sq (by norm_num)).symm, ← sqrt_mul (by norm_num)]
      refine sqrt_le_sqrt ?_
      have : (m:ℝ) * log n ≤ 3 / 2 * b * (4 * log b) := by
        exact mul_le_mul hm hlog.1 (log_natCast_nonneg n) (by positivity)
      nlinarith [mul_pos hb0 (show 0 < log b by linarith [hlog.2])]
    have h4 : unitScale f f' n = Noise.l2 f * √(b * log b) / n := rfl
    calc _ ≤ C₁ * (3 * √(b * log b)) / n := by gcongr
      _ = 3 * C₁ / Noise.l2 f * unitScale f f' n := by rw [h4]; field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hsub : {X : Fin n → ℝ | ¬ (Inside X ∧ (∀ m : ℕ, 0 < m → unitRisk f n - C * unitScale f f' n ≤
      lossAt f m X) ∧ ∀ m ∈ win f' 2 n, riskAt f n m - C * unitScale f f' n ≤ lossAt f m X)} ⊆
      {X | ¬ (Inside X ∧ ∀ m : ℕ, 1 / 2 * b ≤ m → (m:ℝ) ≤ 1 * n →
        -noise f m X ≤ C₁ * √(m * log n) / n)} ∪
      {X | ¬ (Inside X ∧ ∀ m : ℕ, 0 < m → 1 / 2 * b < |(m:ℝ) - b| →
        unitRisk f n + c * ((m + b) / n) ≤ lossAt f m X)} := by
    intro X hX
    by_contra hc'
    rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_not, not_not] at hc'
    obtain ⟨⟨hin, a1⟩, -, a2⟩ := hc'
    have key (m : ℕ) (hm : |(m:ℝ) - b| ≤ 1 / 2 * b) :
        0 < m ∧ riskAt f n m - C * unitScale f f' n ≤ lossAt f m X := by
      have h5 := abs_le.mp hm
      have hm0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
      have h6 := (a1 m (by linarith) (by linarith)).trans (hroot m (by linarith))
      refine ⟨hm0, ?_⟩
      rw [lossAt_eq_noise hf hm0 hn hin]; linarith
    refine hX ⟨hin, fun m hm => ?_, fun m hm => ?_⟩
    · rcases le_or_gt |(m:ℝ) - b| (1 / 2 * b) with h | h
      · linarith [(key m h).2, unitRisk_le f n hm]
      · have := a2 m hm h
        have : 0 ≤ c * ((m + b) / n) := by positivity
        nlinarith [mul_pos hC hγ]
    · have := ((mem_win two_pos hb0).mp hm).half le_rfl
      exact (key m (by linarith)).2
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (C₁ / n) + ENNReal.ofReal (C₂ / n) :=
      (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = ENNReal.ofReal ((C₁ + C₂) / n) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr; exact le_max_left _ _

/-- A quantity of the size of the risk times O(1/n) is negligible. -/
theorem crude_small (hf : UnitH1 f f') (C : ℝ) {ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (bestCount f' n / n) / n ≤ ε * unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  filter_upwards [small_scale hf (C * (slopeEnergy f' + 1)) hε, scale_facts hf (slopeEnergy f' + 1)]
    with n h1 ⟨hn, hb1, hbA, _⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine le_trans ?_ h1
  have hcube := bestCount_cube hA n
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have h2 : b ≤ n := by
    have : slopeEnergy f' * b ≤ slopeEnergy f' * (n / 6) := by
      calc _ ≤ b ^ 2 * b := by gcongr; nlinarith
        _ = _ := by linarith [show b ^ 2 * b = b ^ 3 by ring]
    have := le_of_mul_le_mul_left this hA
    linarith
  have h3 : 1 ≤ √b := one_le_sqrt.mpr hb1.le
  calc C * (b / n) / n ≤ C * (n / n) / n := by gcongr
    _ = C * 1 * (1 / n) := by rw [div_self hn'.ne']; ring
    _ ≤ C * (slopeEnergy f' + 1) * (√b / n) := by gcongr; linarith
    _ = _ := rfl

/-- **The loss at one number of bins near m₀ is the risk up to o(γ_n), in mean.** -/
theorem point_mean (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∃ T : ℕ, 2 ≤ T ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m ∈ win f' T n, riskAt f n m ≤ 4 * (bestCount f' n / n) →
      ∫ X, |lossAt f m X - riskAt f n m| ∂sampleLaw f n ≤ ε * unitScale f f' n := by
  obtain ⟨C, hC, hfl⟩ := loss_floor hf
  set η := min (ε / 8) (ε / (8 * C))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ ε / 8 := min_le_left _ _
  have hη2 : η * C ≤ ε / 8 := by
    calc _ ≤ ε / (8 * C) * C := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨T, hT, hup⟩ := noise_upper hf hη
  refine ⟨T, hT, ?_⟩
  filter_upwards [hfl, hup, scale_facts hf 1, crude_small hf (4 * C) (by positivity)
    (show 0 < ε / 8 by positivity)] with n h1 h2 ⟨hn, hb1, _, _, hγ, _⟩ h3 m hm hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < bestCount f' n := by linarith
  have := hf.isProbability_sample n
  set P := sampleLaw f n
  set γ := unitScale f f' n
  have hnear := (mem_win (by omega) hb0).mp hm
  have hm2 : m ∈ win f' 2 n := (mem_win two_pos hb0).mpr (hnear.mono hT)
  have hm0 : 0 < m := by
    have := (abs_le.mp (hnear.half hT)).1
    exact_mod_cast (show (0:ℝ) < m by linarith)
  have hmeas : Measurable fun X : Fin n → ℝ => lossAt f m X :=
    measurable_loss (by positivity : (0:ℝ) < 1 / (m : ℕ)) hf.memLp n
  let g (X : Fin n → ℝ) : ℝ := max (riskAt f n m - lossAt f m X) 0
  have hg : Measurable g := (measurable_const.sub hmeas).max measurable_const
  have hloss (X : Fin n → ℝ) : 0 ≤ lossAt f m X := loss_nonneg _ _ _ _
  have hi := integrable_lossAt hf hm0 hn
  have key := mean_le (P := P) hg (a := η * γ) (C := C * γ) (B := 4 * (bestCount f' n / n))
    (fun X => le_max_right _ _) (fun X => max_le (by linarith [hloss X]) (by positivity))
    (by positivity) (by positivity)
  have p1 : P.real {X | η * γ < g X} ≤ η := by
    refine ENNReal.toReal_le_of_le_ofReal hη.le (le_trans (measure_mono_ae ?_)
      (h2 {m} (Finset.singleton_subset_iff.mpr hm)))
    filter_upwards [hf.ae_mem n] with X hX h
    have h : η * γ < g X := h
    refine ⟨m, Finset.mem_singleton_self m, ?_⟩
    have h4 : η * γ < riskAt f n m - lossAt f m X := by
      rcases lt_max_iff.mp h with h | h
      · exact h
      · exact absurd h (not_lt.mpr (by positivity))
    rw [lossAt_eq_noise hf hm0 hn hX] at h4
    have h5 : lev (bestCount f' n) (({m} : Finset ℕ).card) = 0 := by simp [lev]
    rw [h5, zero_add]; linarith
  have p2 : P.real {X | C * γ < g X} ≤ C / n := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono ?_) h1)
    intro X h hc
    have h : C * γ < g X := h
    have := hc.2.2 m hm2
    rcases lt_max_iff.mp h with h | h
    · linarith
    · exact absurd h (not_lt.mpr (by positivity))
  have hig : Integrable g P := (((integrable_const _).sub hi).sup (integrable_zero _ _ _))
  have hint : ∫ X, |lossAt f m X - riskAt f n m| ∂P = 2 * ∫ X, g X ∂P := by
    have e (X : Fin n → ℝ) : |lossAt f m X - riskAt f n m| =
        (lossAt f m X - riskAt f n m) + 2 * g X := by
      simp only [g]
      rcases le_total (lossAt f m X) (riskAt f n m) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    simp_rw [e]
    rw [integral_add (f := fun X => lossAt f m X - riskAt f n m) (hi.sub (integrable_const _))
      (hig.const_mul 2),
      integral_sub hi (integrable_const _), integral_const_mul]
    have : ∫ X, lossAt f m X ∂sampleLaw f n = riskAt f n m := rfl
    simp [P, this]
  rw [hint]
  have q1 : C * γ * P.real {X | η * γ < g X} ≤ C * γ * η := by gcongr
  have q2 : 4 * (bestCount f' n / n) * P.real {X | C * γ < g X} ≤
      4 * (bestCount f' n / n) * (C / n) := by gcongr
  have q3 : 4 * (bestCount f' n / n) * (C / n) = 4 * C * (bestCount f' n / n) / n := by ring
  have q4 := mul_le_mul_of_nonneg_right hη1 hγ.le
  have q5 := mul_le_mul_of_nonneg_right hη2 hγ.le
  nlinarith

end OracleCount.RegularSecond.Formula
