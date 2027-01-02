module

public import RegularSecond.Formula.Rate

/-! # Section 5, upper bound: the largest gain over any set of numbers of bins near m₀ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula
open Noise

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- The Gaussian maximum over a subset S of the window. -/
theorem unit_gauss_upper_rate (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∃ T : ℕ, 2 ≤ T ∧
    ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ M : ℕ, 0 < M → n ≤ M → (∀ m ∈ menuF n, m ∣ M) → ∀ S ⊆ win f' T n,
    (normalLaw (Fin M)).real {w | ∃ m ∈ S, (lev (bestCount f' n) S.card + ε) * unitScale f f' n <
      -cen (win f' T n) (gNoise f n M w) m} ≤ (n:ℝ)^(-α) := by
  set x := min (1 / 2) (ε / 8)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := min_le_left _ _
  have hx2 : x ≤ ε / 8 := min_le_right _ _
  obtain ⟨T, hT, hcov⟩ := cen_cov hf (show 0 < x / 66 / 3 by positivity)
  obtain ⟨q, hq, hop⟩ := cenL_op hf
  set η := 3 / 4 * x ^ 2
  have hη : 0 < η := by positivity
  refine ⟨T,hT,(η*x)/4,by positivity,?_⟩
  have hpow := best_rate hf (show 0 < η * x by positivity)
  filter_upwards [hcov, hop T hT, win_facts hf hT, scale_facts hf (max (2 * T) 6),
    op_small hf (q := q) (show 0 < x / 66 by positivity), hpow]
    with n h1 h2 ⟨_, h3⟩ ⟨hn, hb1, hbT, hlb, hγ, hV⟩ h5 h6 M hM hnM hd S hS
  have hbT' := (le_max_left _ _).trans hbT
  have hlb' := (le_max_right _ _).trans hlb
  have hcW : (S.card : ℝ) ≤ 3 * bestCount f' n :=
    (by exact_mod_cast Finset.card_le_card hS : (S.card:ℝ) ≤ (win f' T n).card).trans
      (win_card hT hbT').2
  set b := bestCount f' n
  set γ := unitScale f f' n
  set V := vol f f' n
  have hb0 : 0 < b := by linarith
  have hlb0 : 0 < log b := by linarith
  -- the number of variables, at least a small power of m₀
  set N := max (S.card:ℝ) (b ^ η)
  have hbη : 1 ≤ b ^ η := one_le_rpow hb1.le hη.le
  have hN1 : 1 ≤ N := hbη.trans (le_max_right _ _)
  have hNb : N ≤ 3 * b := by
    refine max_le hcW ?_
    calc b ^ η ≤ b ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hb1.le (by simp only [η]; nlinarith)
      _ ≤ _ := by rw [rpow_one]; linarith
  have hσ : 0 < √(V / 3) := sqrt_pos.mpr (by positivity)
  have hmax := maxima_upper (ε := x) ⟨hx0, by linarith⟩ (κ := Fin M) (ι := {m // m ∈ S})
    (fun i => -cenL f' f T n M i) (fun _ => 0) (N := N) (σ := √(V / 3)) (q := q / n) hN1
    (by rw [Fintype.card_coe]; exact le_max_left _ _) hσ
    (fun i => by rw [Matrix.IsSymm, Matrix.transpose_neg, (h2 M hM hd i (hS i.2)).1])
    (fun i => opBound_neg (h2 M hM hd i (hS i.2)).2)
    (by
      refine le_trans ?_ h5
      gcongr
      exact sqrt_le_sqrt (by gcongr))
    (fun i => by
      rw [gVar_neg, sq_sqrt (by positivity)]
      have := (abs_le.mp (h1 M hM hnM hd i (hS i.2)).1).2
      linarith) (z := 0) le_rfl
  refine le_trans (measureReal_mono fun w hw => ?_) (hmax.trans ?_)
  · obtain ⟨m, hm, h⟩ := hw
    refine ⟨⟨m, hm⟩, ?_⟩
    rw [gForm_neg]
    rw [cen_gNoise (fun k hk => (h3 k hk).2.2.1) (hS hm)] at h
    refine le_trans ?_ h.le
    rw [add_zero, show √(V / 3) * ((1 + x) * gLevel N) = (1 + x) * (√(V / 3) * gLevel N) by ring,
      lev_scale hn hb1 hN1, ← mul_assoc]
    gcongr
    have hlogS : 0 ≤ log (S.card:ℝ) := log_natCast_nonneg _
    have k1 : lev b N ≤ lev b S.card + x := by
      refine lev_add hlb0 hx0.le hlogS ?_
      rcases max_cases (S.card:ℝ) (b ^ η) with ⟨e, _⟩ | ⟨e, _⟩
      · simp only [N, e]
        have : 0 ≤ 3 / 4 * x ^ 2 * log b := by positivity
        linarith
      · simp only [N, e]; rw [log_rpow hb0]; simp only [η]; linarith
    have k2 : lev b N ≤ 2 := by
      refine lev_le hlb0 (by norm_num) ?_
      have : log N ≤ log 3 + log b := by
        rw [← log_mul (by norm_num) hb0.ne']; exact log_le_log (by linarith) hNb
      have h3 : log 3 ≤ 2 := by
        have := log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
      linarith
    nlinarith
  · rw [zero_mul, neg_zero, exp_zero, mul_one]
    refine le_trans ?_ h6
    calc _ ≤ (b ^ η) ^ (-x) := rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by linarith)
      _ = _ := by rw [← rpow_mul hb0.le, mul_neg]

theorem gauss_upper (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∃ T : ℕ, 2 ≤ T ∧ ∀ᶠ n : ℕ in atTop,
    ∀ M : ℕ, 0 < M → n ≤ M → (∀ m ∈ menuF n, m ∣ M) → ∀ S ⊆ win f' T n,
    (normalLaw (Fin M)).real {w | ∃ m ∈ S, (lev (bestCount f' n) S.card + ε) * unitScale f f' n <
      -cen (win f' T n) (gNoise f n M w) m} ≤ ε := by
  obtain ⟨T,hT,α,hα,h⟩ := unit_gauss_upper_rate hf hε
  have h0 := (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨T,hT,?_⟩
  filter_upwards [h,h0.eventually_le_const hε] with n hn hs M hM hnM hd S hS
  exact (hn M hM hnM hd S hS).trans hs

/-- **Upper bound.** -/
theorem unit_noise_upper_rate (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∃ T : ℕ, 2 ≤ T ∧ ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ S ⊆ win f' T n, sampleLaw f n {X | ∃ m ∈ S, (lev (bestCount f' n) S.card + ε) *
      unitScale f f' n < -noise f m X} ≤ ENNReal.ofReal ((n:ℝ)^(-c)) := by
  obtain ⟨T, hT, a, ha, hG⟩ := unit_gauss_upper_rate hf (show 0 < ε / 4 by positivity)
  obtain ⟨C, hC, M, htr⟩ := cen_transfer hf
  obtain ⟨b,hb,havg⟩ := average_rate hf (show 0 < ε / 4 by positivity) hT
  obtain ⟨c,hc,hcombine⟩ := combine_rates ha hb C
  refine ⟨T,hT,c,hc,?_⟩
  filter_upwards [hG, htr, win_facts hf hT, log_le_scale hf 5 (show 0 < ε / 8 by positivity),
    havg,hcombine] with n h1 ⟨hM, hnM, hd, h2⟩ ⟨_, h3⟩ h4 h5 h6 S hS
  set γ := unitScale f f' n
  set l := lev (bestCount f' n) S.card
  let P (c : ℝ) : Set (ℕ → ℝ) := {z | ∃ m ∈ S, c * γ < -z m}
  have hPm (c : ℝ) : MeasurableSet (P c) := by
    have : P c = ⋃ m ∈ S, {z | c * γ < -z m} := by ext; simp [P]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun m _ =>
      measurableSet_lt measurable_const (measurable_pi_apply m).neg
  have h7 := h2 (win f' T n) (fun m hm => (h3 m hm).2.2.1) (P (l + ε / 2)) (P (l + ε / 4)) (hPm _)
    (hPm _) fun x y hxy ⟨m, hm, h⟩ => ⟨m, hm, by linarith [(abs_le.mp (hxy m (hS hm))).1]⟩
  have h8 : normalLaw (Fin (M n)) {w | cen (win f' T n) (gNoise f n (M n) w) ∈ P (l + ε / 4)} ≤
      ENNReal.ofReal ((n:ℝ)^(-a)) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (h1 (M n) hM hnM hd S hS)
  calc _ ≤ sampleLaw f n ({X | cen (win f' T n) (fun m => noise f m X) ∈ P (l + ε / 2)} ∪
        {X | ε / 4 * γ < |(∑ m ∈ win f' T n, noise f m X) / (win f' T n).card|}) := by
        refine measure_mono fun X hX => ?_
        obtain ⟨m, hm, h⟩ := hX
        by_contra hc
        simp only [mem_union, not_or] at hc
        obtain ⟨c1, c2⟩ := hc
        rw [mem_ofPred_eq, not_lt] at c2
        refine c1 ⟨m, hm, ?_⟩
        have c3 := (abs_le.mp c2).1
        have hγ : 0 ≤ γ := by
          have : (0:ℝ) ≤ log n ^ 5 / n := by
            have := log_natCast_nonneg n; positivity
          nlinarith
        rw [cen]; nlinarith
    _ ≤ (ENNReal.ofReal (C / n) + ENNReal.ofReal ((n:ℝ)^(-a))) + ENNReal.ofReal ((n:ℝ)^(-b)) :=
        (measure_union_le _ _).trans (add_le_add (h7.trans (by gcongr)) h5)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal h6

theorem noise_upper (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∃ T : ℕ, 2 ≤ T ∧ ∀ᶠ n : ℕ in atTop,
    ∀ S ⊆ win f' T n, sampleLaw f n {X | ∃ m ∈ S, (lev (bestCount f' n) S.card + ε) *
      unitScale f f' n < -noise f m X} ≤ ENNReal.ofReal ε := by
  obtain ⟨T,hT,α,hα,h⟩ := unit_noise_upper_rate hf hε
  have h0 := (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨T,hT,?_⟩
  filter_upwards [h,h0.eventually_le_const hε] with n hn hs S hS
  exact (hn S hS).trans (ENNReal.ofReal_le_ofReal hs)

end OracleCount.RegularSecond.Formula
