module

public import RegularSecond.LineGap.Floor
public import RegularSecond.LineGap.Bar

/-! # The best grid has about m₀ bins per unit length

There is no tail condition: only a lower bound for the noise that holds for all grids at once, and
Markov's inequality for one reference grid. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {f f' : ℝ → ℝ} {Ω : Set ℝ}

/-- One grid whose noise is at least (1-δ)/(nh) off a small event is not much above 1/(nh). -/
theorem noise_top (hf : WeakDensity f) {n : ℕ} (hn : 0 < n) {h a : ℝ} (hh : 0 < h) {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hlow : ∀ Y ∉ A, (1 - δ) / (n * h) ≤ noise f h a Y) :
    sampleLaw f n {Y | (1 + ρ) / (n * h) ≤ noise f h a Y} ≤
      ENNReal.ofReal ((δ + (sampleLaw f n).real A) / ρ) := by
  have hprob := hf.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnh : 0 < n * h := by positivity
  have hli := integrable_loss_weak (a := a) hf hh n
  have e (Y : Fin n → ℝ) : noise f h a Y = loss f h a Y - bias f h a := by
    rw [loss_eq hh hf.sq]; ring
  have hNi : Integrable (fun Y : Fin n → ℝ => noise f h a Y) (sampleLaw f n) := by
    simp only [e]; exact hli.sub (integrable_const _)
  have hmean : ∫ Y, noise f h a Y ∂sampleLaw f n ≤ 1 / (n * h) := by
    simp only [e]
    rw [integral_sub hli (integrable_const _), integral_const, probReal_univ, one_smul]
    have := risk_le_weak (a := a) hf hh hn
    unfold risk at this
    linarith
  let V (Y : Fin n → ℝ) : ℝ := n * h * noise f h a Y - (1 - δ) + A.indicator 1 Y
  have hV0 (Y) : 0 ≤ V Y := by
    by_cases hY : Y ∈ A
    · simp only [V, indicator_of_mem hY, Pi.one_apply]
      have := mul_nonneg hnh.le (noise_nonneg f h a Y)
      linarith
    · simp only [V, indicator_of_notMem hY]
      have := hlow Y hY
      rw [div_le_iff₀ hnh] at this
      linarith
  have i1 : Integrable (A.indicator (1 : (Fin n → ℝ) → ℝ)) (sampleLaw f n) :=
    (integrable_const (1:ℝ)).indicator hA
  have i2 : Integrable (fun Y : Fin n → ℝ => n * h * noise f h a Y - (1 - δ)) (sampleLaw f n) :=
    (hNi.const_mul _).sub (integrable_const _)
  have hVi : Integrable V (sampleLaw f n) := i2.add i1
  have hVm : ∫ Y, V Y ∂sampleLaw f n ≤ δ + (sampleLaw f n).real A := by
    simp only [V]
    rw [integral_add i2 i1,
      integral_sub (hNi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, integral_indicator_one hA]
    have : n * h * ∫ Y, noise f h a Y ∂sampleLaw f n ≤ n * h * (1 / (n * h)) := by gcongr
    rw [mul_one_div_cancel hnh.ne'] at this
    linarith
  have hM := mul_meas_ge_le_integral_of_nonneg (.of_forall hV0) hVi ρ
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hρ, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun Y hY => ?_) hρ.le) (hM.trans hVm)
  have h1 : (1 + ρ) / (n * h) ≤ noise f h a Y := hY
  rw [div_le_iff₀ hnh] at h1
  have h2 : 0 ≤ A.indicator (1 : (Fin n → ℝ) → ℝ) Y := indicator_nonneg (fun _ _ => zero_le_one) _
  change ρ ≤ V Y
  simp only [V]; linarith

/-- The reference grid. -/
theorem ref_bias (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, bias f (1 / ⌈lineCount f' n⌉₊) 0 ≤ (1 / 2 + ρ) * (lineCount f' n / n) := by
  have hA := LineH1.slope_pos hΩ hf
  set A := ∫ x, f' x ^ 2 with hAd
  obtain ⟨h₀, h0, _, hb⟩ := LineH1.bias_limit hΩ hf (show 0 < ρ * A / 6 by positivity)
  filter_upwards [(LineH1.count_tendsto hΩ hf).eventually_ge_atTop (max 1 (1 / h₀)),
    eventually_gt_atTop 0] with n h1 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set m := lineCount f' n with hm
  have m1 : 1 ≤ m := (le_max_left _ _).trans h1
  have m2 : 1 / h₀ ≤ m := (le_max_right _ _).trans h1
  have m0 : 0 < m := by linarith
  have hc : m ≤ ⌈m⌉₊ := Nat.le_ceil _
  have hc0 : (0:ℝ) < ⌈m⌉₊ := by linarith
  have hcube : m ^ 3 = A * n / 6 := LineH1.count_cube hΩ hf n
  set h : ℝ := 1 / ⌈m⌉₊ with hh
  have hh0 : 0 < h := by positivity
  have h2 : h ≤ 1 / m := one_div_le_one_div_of_le m0 hc
  have h3 : h ≤ h₀ := h2.trans (by rw [one_div_le m0 h0]; exact m2)
  have h4 := (abs_le.1 (hb h 0 ⟨hh0, .inr rfl⟩ h3)).2
  have h5 : h ^ 2 ≤ (1 / m) ^ 2 := by gcongr
  calc _ ≤ A / 12 * h ^ 2 + ρ * A / 6 * h ^ 2 := by linarith
    _ ≤ A / 12 * (1 / m) ^ 2 + ρ * A / 6 * (1 / m) ^ 2 := by gcongr
    _ = (1 / 2 + ρ) * (A * n / 6 / m ^ 2 / n) := by field_simp; ring
    _ = _ := by rw [← hcube]; field_simp

/-- **Localization.** The grids with 1/h far from m₀ are not near the best. -/
theorem far_grids_of (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {𝒢 : Set (ℝ × ℝ)}
    (hfitG : ∀ {G : ℝ × ℝ}, G ∈ 𝒢 → OracleCount.RegularSecond.Fits Ω G.1 G.2)
    (hcount : ∀ {m : ℕ}, 0 < m → ((1 / (m:ℝ), 0) : ℝ × ℝ) ∈ 𝒢) {κ : ℝ} (hκ : 0 < κ) : ∃ c > (0:ℝ), ∀ τ > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ∃ G ∈ 𝒢,
      κ * lineCount f' n < |1 / G.1 - lineCount f' n| ∧
        loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + c * (lineCount f' n / n)} ≤ ENNReal.ofReal τ := by
  have hw := line_weak hΩ hf
  obtain ⟨c', hc', hgap⟩ := LineH1.bias_gap hΩ hf hκ
  obtain ⟨c₀, hc₀, hbl⟩ := LineH1.bias_lower hΩ hf
  set ρ := min (c' / 8) (1 / 16) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ c' / 8 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 16 := min_le_right _ _
  refine ⟨ρ, hρ0, fun τ hτ => ?_⟩
  set δ := min (min (1 / 3) (c' / 2)) (τ * ρ / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ c' / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ τ * ρ / 4 := min_le_right _ _
  obtain ⟨K, hK, hfl⟩ := noise_floor hw (LineH1.le_bound hΩ hf) (by positivity) hδ0
  filter_upwards [big_ev hΩ hf (le_max_left 1 (max K (max (4 * K / τ) (max (4 * K / (τ * ρ))
    (max 6 (max (3 / c₀) (2 / ρ))))))), hgap, ref_bias hΩ hf hρ0] with n ⟨x, hb⟩ hgn hrn
  have hbX := hb.large
  set X₀ := max 1 (max K (max (4 * K / τ) (max (4 * K / (τ * ρ)) (max 6 (max (3 / c₀) (2 / ρ))))))
  obtain ⟨_, X1, X2, X3, X4, X5, X6⟩ : 1 ≤ X₀ ∧ K ≤ X₀ ∧ 4 * K / τ ≤ X₀ ∧ 4 * K / (τ * ρ) ≤ X₀ ∧
      6 ≤ X₀ ∧ 3 / c₀ ≤ X₀ ∧ 2 / ρ ≤ X₀ := by
    have := le_refl X₀
    simpa only [X₀, max_le_iff] using this
  have hx := hb.x0
  have hx1 := hb.x1
  have hn' := hb.n0
  have hn : 0 < n := by exact_mod_cast hn'
  have m0 := hb.m0
  have hxm := hb.m1
  have hmx := hb.high
  set m := lineCount f' n with hm
  obtain ⟨A, hA, hAm, hAl⟩ := hfl hb X1
  have hprob := hw.isProbability_sample n
  have hAr : (sampleLaw f n).real A ≤ K / x :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA
  -- the reference grid
  have hc : m ≤ ⌈m⌉₊ := Nat.le_ceil _
  have hc2 : (⌈m⌉₊ : ℝ) ≤ m + 1 := (Nat.ceil_lt_add_one m0.le).le
  have hc0 : (0:ℝ) < ⌈m⌉₊ := by linarith
  set h₀ : ℝ := 1 / ⌈m⌉₊ with hh₀
  have hh₀0 : 0 < h₀ := by positivity
  have x40 (t : ℝ) (ht : 0 < t) (h1 : t ≤ 6 * x ^ 34) : 1 / x ^ 40 ≤ 1 / t := by
    refine one_div_le_one_div_of_le ht (h1.trans ?_)
    exact (hb.pw X4 (b := 35) (by norm_num)).trans (pow_le_pow_right₀ hx1 (by norm_num))
  have x34 : 1 ≤ x ^ 34 := one_le_pow₀ hx1
  have href := noise_top (a := 0) hw hn hh₀0 hδ0.le (by linarith) hρ0 hAm fun Y hY =>
    hAl Y hY h₀ 0 (x40 _ hc0 (by linarith))
      (one_div_le_one_div_of_le hx (hxm.trans hc))
  have hmem : ((h₀, 0) : ℝ × ℝ) ∈ 𝒢 := hcount (Nat.ceil_pos.2 m0)
  have hmn : 0 < m / n := by positivity
  have hsub : {X : Fin n → ℝ | ∃ G ∈ 𝒢, κ * m < |1 / G.1 - m| ∧
      loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + ρ * (m / n)} ⊆
      A ∪ {Y | (1 + ρ) / (n * h₀) ≤ noise f h₀ 0 Y} := by
    rintro Y ⟨⟨h, a⟩, hG, hfar, hY⟩
    by_contra hc'
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc'
    obtain ⟨hYA, hYr⟩ := hc'
    simp only at hfar hY
    have hfit := hfitG hG
    have hh : 0 < h := hfit.1
    have hbest : bestLoss 𝒢 f Y ≤ (3 / 2 + 3 * ρ) * (m / n) := by
      refine (bestLoss_le f Y hmem).trans ?_
      rw [loss_eq hh₀0 hw.sq]
      have e1 : (1 + ρ) / (n * h₀) = (1 + ρ) * ⌈m⌉₊ / n := by rw [hh₀]; field_simp
      have e2 : (1 + ρ) * (⌈m⌉₊:ℝ) ≤ (1 + 2 * ρ) * m := by
        rw [div_le_iff₀ hρ0] at X6
        have : 2 ≤ m * ρ := X6.trans (by gcongr; linarith)
        have : (1 + ρ) * (⌈m⌉₊:ℝ) ≤ (1 + ρ) * (m + 1) := by gcongr
        nlinarith
      have e3 : (1 + ρ) * (⌈m⌉₊:ℝ) / n ≤ (1 + 2 * ρ) * m / n := by gcongr
      calc _ ≤ (1 / 2 + ρ) * (m / n) + (1 + 2 * ρ) * m / n := by linarith
        _ = _ := by ring
    have hloss : loss f h a Y ≤ (3 / 2 + 4 * ρ) * (m / n) := by
      calc _ ≤ _ := hY
        _ ≤ (3 / 2 + 3 * ρ) * (m / n) + ρ * (m / n) := by gcongr
        _ = _ := by ring
    rw [loss_eq hh hw.sq] at hloss
    have hb0 := bias_nonneg f h a
    have hn0 := noise_nonneg f h a Y
    rcases le_or_gt h (1 / (3 * m)) with h1 | h1
    · -- many bins
      set H := 1 / (3 * m)
      have hH : 0 < H := by positivity
      set r := ⌊H / h⌋₊
      have hr1 : 1 ≤ H / h := by rwa [le_div_iff₀ hh, one_mul]
      have hr : 0 < r := Nat.floor_pos.2 hr1
      have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
      have r1 : r * h ≤ H := by rw [← le_div_iff₀ hh]; exact Nat.floor_le (by positivity)
      have r2 : H < (r + 1) * h := by rw [← div_lt_iff₀ hh]; exact Nat.lt_floor_add_one _
      have r3 : 1 / (6 * m) ≤ r * h := by
        have e : 1 / (6 * m) = H / 2 := by simp only [H]; field_simp; norm_num
        rw [e]; nlinarith
      have h2 := hAl Y hYA (r * h) a ((x40 (6 * m) (by positivity) (by gcongr)).trans r3)
        (r1.trans (one_div_le_one_div_of_le hx (by linarith)))
      have h3 := noise_merge_weak (a := a) hw hh hn hr Y
      have h4 : 2 * (m / n) ≤ (1 - δ) / (n * (r * h)) := by
        have hrh : 0 < r * h := by positivity
        calc 2 * (m / n) = (2 / 3) / (n * H) := by simp only [H]; field_simp
          _ ≤ (1 - δ) / (n * (r * h)) := by
              have : (2:ℝ) / 3 ≤ 1 - δ := by linarith
              gcongr
      have : (3 / 2 + 4 * ρ) * (m / n) < 2 * (m / n) ∨ (3 / 2 + 4 * ρ) * (m / n) ≤ 2 * (m / n) :=
        .inr (by gcongr; linarith)
      have h5 : 0 < bias f h a := by
        refine lt_of_lt_of_le ?_ (hbl h a hfit)
        positivity
      rcases this with h | h <;> linarith
    · rcases le_or_gt h (1 / x) with h2 | h2
      · -- the middle range
        have h3 := hAl Y hYA h a ((x40 (3 * m) (by positivity) (by linarith)).trans h1.le) h2
        have h4 := hgn h a hfit hfar
        have h5 := risk_le_weak (a := a) hw hh hn
        have h6 : (1 - δ) / (n * h) = 1 / (n * h) - δ * (1 / h / n) := by field_simp
        have h7 : c' * ((1 / h + m) / n) = c' * (1 / h / n) + c' * (m / n) := by ring
        have h8 : 0 < 1 / h / n := by positivity
        have h9 : δ * (1 / h / n) ≤ c' * (1 / h / n) := by gcongr; linarith
        have h10 : 4 * ρ * (m / n) < c' * (m / n) := by gcongr; linarith
        linarith
      · -- few bins
        have h3 := hbl h a hfit
        have h4 : 1 / x ≤ min h 1 := le_min h2.le (by rw [div_le_one hx]; exact hx1)
        have h5 : c₀ * (1 / x) ^ 2 ≤ c₀ * min h 1 ^ 2 := by gcongr
        have h6 : 3 * (m / n) < c₀ * (1 / x) ^ 2 := by
          rw [div_le_iff₀ hc₀] at X5
          have h7 : 3 ≤ x * c₀ := X5.trans (by gcongr)
          calc 3 * (m / n) ≤ x * c₀ * (x ^ 34 / x ^ 100) := by rw [hb.pow]; gcongr
            _ = c₀ * (1 / x) ^ 2 * (1 / x ^ 63) := by field_simp
            _ < c₀ * (1 / x) ^ 2 * 1 := by
                have h6x : 1 < x := by linarith
                gcongr
                rw [div_lt_one (by positivity)]
                exact one_lt_pow₀ h6x (by norm_num)
            _ = _ := mul_one _
        have h7 : (3 / 2 + 4 * ρ) * (m / n) ≤ 3 * (m / n) := by gcongr; linarith
        linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA href).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have t1 : K / x ≤ τ / 4 := by
    rw [div_le_iff₀ hτ] at X2
    have : X₀ * τ ≤ x * τ := by gcongr
    rw [div_le_iff₀ hx]; linarith
  have t2 : K / x ≤ τ * ρ / 4 := by
    rw [div_le_iff₀ (by positivity)] at X3
    have : X₀ * (τ * ρ) ≤ x * (τ * ρ) := by gcongr
    rw [div_le_iff₀ hx]; linarith
  have t3 : (δ + (sampleLaw f n).real A) / ρ ≤ τ / 2 := by
    rw [div_le_iff₀ hρ0]; linarith
  linarith

theorem far_grids (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ lineFamilies Ω) {κ : ℝ} (hκ : 0 < κ) : ∃ c > (0:ℝ), ∀ τ > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ∃ G ∈ 𝒢,
      κ * lineCount f' n < |1 / G.1 - lineCount f' n| ∧
        loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + c * (lineCount f' n / n)} ≤ ENNReal.ofReal τ :=
  far_grids_of hΩ hf (fun h => fits_of_mem h𝒢 h) (fun h => nat_mem h𝒢 h) hκ

end OracleCount.RegularSecond.LineGap
