module

public import LineSlope.Refine
public import SlopeRule.Main

/-! # On the line a consistent slope is enough

`line_slope_oracle` holds for every n ≥ 2: over the fits with bins of length at most w, the
minimizer of the criterion with any slope s has loss at most

  oracle + 4 S/w + 4 √(8 w S + 8 w⁴ ∫ f'²) ‖s - f'‖ + τ.

S does not depend on s and has mean at most A/n. The slope may use the same sample.

`line_slope_sharp`: if the mean squared error of the slope tends to zero, at any rate, then the
scaled risk is within η of the limit of the oracle risk for w = β n^{-1/3} with β large.
`line_slope_sharp_grow`: with β n → ∞ slowly the limit is exact. The density is any f in H¹(ℝ). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk FrequencyRule
variable {f s : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w τ : ℝ}

/-- All knots are rational. -/
def RatKnots (B : Bins) : Prop := ∀ e ∈ B, (∃ q : ℚ, (q:ℝ) = e.1) ∧ ∃ q : ℚ, (q:ℝ) = e.2

/-- B has bins of length at most w, and its criterion is within τ of the infimum over the fits with
such bins and rational knots. This is weaker than `LineSlopeFit`, and a rule that searches a
countable set can satisfy it. -/
def LineSlopeRat (X : Fin n → ℝ) (w : ℝ) (s : ℝ → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  LineShort X w B ∧ ∀ C, LineShort X w C → RatKnots C → lineCrit X s B ≤ lineCrit X s C + τ

theorem LineSlopeFit.rat (h : LineSlopeFit X w s τ B) : LineSlopeRat X w s τ B :=
  ⟨h.1, fun C hC _ => h.2 C hC⟩

/-- The comparison with the oracle at one sample. -/
theorem slope_compare {S : ℝ} {D : ℝ → ℝ} (h : LineH1 f) (hs : MemLp s 2 volume) (hw : 0 < w)
    (hD : ErrBound f X w S D) (hB : LineSlopeRat X w s τ B) :
    lineLoss f X B ≤ lineOracle f X + 4 / w * S + τ + 4 * (√(8 * w * S +
      8 * w ^ 4 * ∫ x, deriv f x ^ 2) * √(∫ x, (s x - deriv f x) ^ 2)) := by
  set G := √(8 * w * S + 8 * w ^ 4 * ∫ x, deriv f x ^ 2) * √(∫ x, (s x - deriv f x) ^ 2)
  have hc {C : Bins} (hC : LineShort X w C) : |lineCrit X s C - lineCrit X (deriv f) C| ≤ 2 * G :=
    (crit_sub h hs hC.1).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (gap_norm h hw.le hD hC)) (Real.sqrt_nonneg _)) zero_le_two)
  have key (C : Bins) (hC : LineFit X C) :
      lineLoss f X B - (4 / w * S + τ + 4 * G) ≤ lineLoss f X C := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨R, hR, hlt⟩ := hC.exists_rational h.density.integrable h.density.sq hε
    have hr : RatKnots (refine w (ratBins R)) := refine_rat fun e he => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp he
      exact ⟨⟨_, rfl⟩, _, rfl⟩
    have hS := refine_short hw hR
    have h1 := hB.2 _ hS hr
    have h2 := refine_loss h hw hD hR
    have h3 := abs_le.mp (hc hB.1)
    have h4 := abs_le.mp (hc hS)
    rw [lineLoss_slope h hS.1] at h2
    rw [lineLoss_slope h hB.1.1]
    linarith [h3.1, h4.2]
  have : Nonempty {C : Bins // LineFit X C} := ⟨⟨B, hB.1.1⟩⟩
  have := le_ciInf fun C : {C : Bins // LineFit X C} => key C C.2
  change _ ≤ lineOracle f X at this
  linarith

/-- **An oracle inequality for every n ≥ 2**, for all slopes and all minimizers at once. -/
theorem line_slope_oracle : ∃ A : ℝ, 0 < A ∧ ∀ {f : ℝ → ℝ}, LineH1 f → ∀ n : ℕ, 2 ≤ n →
    ∀ w : ℝ, 0 < w → 3 * w * ((∫ x, f x ^ 2) + 1) ≤ 1/4 →
    ∃ S : (Fin n → ℝ) → ℝ, Integrable S (sampleLaw n (tailLaw f)) ∧ (∀ X, 0 ≤ S X) ∧
      (∫ X, S X ∂sampleLaw n (tailLaw f)) ≤ A / n ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ (s : ℝ → ℝ) (τ : ℝ) (B : Bins), MemLp s 2 volume →
        LineSlopeRat X w s τ B →
        lineLoss f X B ≤ lineOracle f X + 4 / w * S X + τ + 4 * (√(8 * w * S X +
          8 * w ^ 4 * ∫ x, deriv f x ^ 2) * √(∫ x, (s x - deriv f x) ^ 2)) := by
  obtain ⟨A, hA, hu⟩ := line_sup
  refine ⟨A, hA, fun {f} h n hn w hw hs => ?_⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := hu h n hn w hw hs
  refine ⟨S, h1, h2, h3, h4.mono fun X ⟨D, hD⟩ s τ B hs hB => slope_compare h hs hw hD hB⟩

private theorem young4 {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ) :
    4 * (√a * √b) ≤ 2 * θ * a + 2 / θ * b := by
  have h1 : 0 ≤ 2 / θ * (θ * √a - √b) ^ 2 := by positivity
  have h2 : 2 / θ * (θ * √a - √b) ^ 2 = 2 * θ * √a ^ 2 - 4 * (√a * √b) + 2 / θ * √b ^ 2 := by
    field_simp; ring
  rw [h2, Real.sq_sqrt ha, Real.sq_sqrt hb] at h1
  linarith

/-- The arithmetic of the scaled bound, with T³ = n, w = β/T and κ = δ/β⁴. -/
private theorem scaled {T β δ A J v e t : ℝ} (hT : 0 < T) (hβ : 1 ≤ β) (hδ : 0 < δ) (hA : 0 < A)
    (hv : v ≤ A / T ^ 3) :
    T ^ 2 * (4 / (β / T) * v + t + (2 * (δ / β ^ 4 * T ^ 2) * (8 * (β / T) * v +
      8 * (β / T) ^ 4 * J) + 2 / (δ / β ^ 4 * T ^ 2) * e)) ≤
      4 * A / β + 16 * δ * (A + J) + (2 / δ * (β ^ 4 * e) + T ^ 2 * t) := by
  have hβ0 : 0 < β := by linarith
  have e1 : T ^ 2 * (4 / (β / T) * v + t + (2 * (δ / β ^ 4 * T ^ 2) * (8 * (β / T) * v +
      8 * (β / T) ^ 4 * J) + 2 / (δ / β ^ 4 * T ^ 2) * e)) =
      (4 * T ^ 3 / β + 16 * δ * T ^ 3 / β ^ 3) * v + 16 * δ * J +
        (2 / δ * (β ^ 4 * e) + T ^ 2 * t) := by field_simp; ring
  have h1 : (4 * T ^ 3 / β + 16 * δ * T ^ 3 / β ^ 3) * v ≤
      (4 * T ^ 3 / β + 16 * δ * T ^ 3 / β ^ 3) * (A / T ^ 3) := by gcongr
  have h2 : (4 * T ^ 3 / β + 16 * δ * T ^ 3 / β ^ 3) * (A / T ^ 3) =
      4 * A / β + 16 * δ * A / β ^ 3 := by field_simp
  have h3 : 16 * δ * A / β ^ 3 ≤ 16 * δ * A :=
    div_le_self (by positivity) (one_le_pow₀ hβ)
  rw [e1]; linarith

/-- One random variable U n bounds the loss of all fits, and n^{2/3} times its mean is at most the
limit of the oracle risk plus η. -/
theorem line_slope_fits (h : LineH1 f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 volume) {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (he : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∫ x, (s n X x - deriv f x) ^ 2 ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw n (tailLaw f)))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℕ → ℝ, (∀ᶠ n in atTop, β₀ ≤ β n) →
      Tendsto (fun n => β n / cbrt n) atTop (𝓝 0) →
      Tendsto (fun n => β n ^ 4 * ∫ X, E n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) →
      ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw n (tailLaw f))) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw n (tailLaw f) ≤
        lineLimit f + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ B : Bins,
        LineSlopeRat X (β n / cbrt n) (s n X) (τ n) B → lineLoss f X B ≤ U n X := by
  have := h.density.prob
  have hprob (n : ℕ) : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by
    unfold sampleLaw; infer_instance
  obtain ⟨A, hA, hO⟩ := line_slope_oracle
  set J := ∫ x, deriv f x ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  refine ⟨1 + 16 * A / η, by positivity, fun β hβ hw hl => ?_⟩
  set δ := η / (64 * (A + J))
  have hδ : 0 < δ := by positivity
  have hδA : 16 * δ * (A + J) = η / 4 := by simp only [δ]; field_simp; ring
  have ev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ β n ∧ 4 * A / β n ≤ η / 4 ∧ 0 < cbrt n ∧
      3 * (β n / cbrt n) * ((∫ x, f x ^ 2) + 1) ≤ 1/4 := by
    have h1 := (hw.const_mul 3).mul_const ((∫ x, f x ^ 2) + 1)
    rw [mul_zero, zero_mul] at h1
    filter_upwards [eventually_ge_atTop 2, hβ, FrequencyRule.cbrt_tendsto.eventually_gt_atTop 0,
      h1.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with n a b c d
    have h2 : 0 < 16 * A / η := by positivity
    refine ⟨a, by linarith, ?_, c, d.le⟩
    rw [div_le_iff₀ (by linarith)]
    have h3 : 16 * A / η ≤ β n := by linarith
    rw [div_le_iff₀ hη] at h3
    linarith
  have hex (n : ℕ) : ∃ S : (Fin n → ℝ) → ℝ, (2 ≤ n ∧ 1 ≤ β n ∧ 4 * A / β n ≤ η / 4 ∧
      0 < cbrt n ∧ 3 * (β n / cbrt n) * ((∫ x, f x ^ 2) + 1) ≤ 1/4) →
      Integrable S (sampleLaw n (tailLaw f)) ∧ (∀ X, 0 ≤ S X) ∧
      (∫ X, S X ∂sampleLaw n (tailLaw f)) ≤ A / n ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ (s : ℝ → ℝ) (τ : ℝ) (B : Bins), MemLp s 2 volume →
        LineSlopeRat X (β n / cbrt n) s τ B →
        lineLoss f X B ≤ lineOracle f X + 4 / (β n / cbrt n) * S X + τ +
          4 * (√(8 * (β n / cbrt n) * S X + 8 * (β n / cbrt n) ^ 4 * J) *
            √(∫ x, (s x - deriv f x) ^ 2)) := by
    by_cases hc : 2 ≤ n ∧ 1 ≤ β n ∧ 4 * A / β n ≤ η / 4 ∧
      0 < cbrt n ∧ 3 * (β n / cbrt n) * ((∫ x, f x ^ 2) + 1) ≤ 1/4
    · obtain ⟨S, hS⟩ := hO h n hc.1 (β n / cbrt n) (div_pos (by linarith [hc.2.1]) hc.2.2.2.1)
        hc.2.2.2.2
      exact ⟨S, fun _ => hS⟩
    · exact ⟨0, fun h' => (hc h').elim⟩
  choose S hS using hex
  let θ (n : ℕ) : ℝ := δ / β n ^ 4 * cbrt n ^ 2
  let U (n : ℕ) (X : Fin n → ℝ) : ℝ := lineOracle f X + (4 / (β n / cbrt n) * S n X + τ n +
    (2 * θ n * (8 * (β n / cbrt n) * S n X + 8 * (β n / cbrt n) ^ 4 * J) + 2 / θ n * E n X))
  have hint : ∀ᶠ n in atTop, Integrable (U n) (sampleLaw n (tailLaw f)) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw n (tailLaw f) ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f) + η / 2 +
          (2 / δ * (β n ^ 4 * ∫ X, E n X ∂sampleLaw n (tailLaw f)) + (n:ℝ)^(2/3:ℝ) * τ n) := by
    filter_upwards [ev, hi] with n hn hE
    obtain ⟨i1, -, i3, -⟩ := hS n hn
    obtain ⟨-, h1, h2, hT, -⟩ := hn
    have j1 : Integrable (fun X => 4 / (β n / cbrt n) * S n X + τ n) (sampleLaw n (tailLaw f)) :=
      (i1.const_mul _).add (integrable_const _)
    have j2 : Integrable (fun X => 8 * (β n / cbrt n) * S n X + 8 * (β n / cbrt n) ^ 4 * J)
      (sampleLaw n (tailLaw f)) := (i1.const_mul _).add (integrable_const _)
    have j3 : Integrable (fun X => 2 * θ n * (8 * (β n / cbrt n) * S n X +
      8 * (β n / cbrt n) ^ 4 * J) + 2 / θ n * E n X) (sampleLaw n (tailLaw f)) :=
      (j2.const_mul _).add (hE.const_mul _)
    have j4 := lineOracle_integrable h n
    refine ⟨j4.add (j1.add j3), ?_⟩
    have q : ∫ X, U n X ∂sampleLaw n (tailLaw f) = _ :=
      (integral_add j4 (j1.add j3)).trans (congrArg _ (integral_add j1 j3))
    rw [q, integral_add (i1.const_mul _)
      (integrable_const _), integral_add (j2.const_mul _) (hE.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add (i1.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul,
      cbrt_sq, mul_add]
    rw [cbrt_cube n] at i3
    have := scaled (J := J) (e := ∫ X, E n X ∂sampleLaw n (tailLaw f)) (t := τ n) hT h1 hδ hA i3
    simp only [θ]
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 / δ * (β n ^ 4 * ∫ X, E n X ∂sampleLaw n (tailLaw f)) +
      (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) := by
    simpa using (hl.const_mul (2 / δ)).add hτ
  refine ⟨U, hint.mono fun n hn => hn.1, ?_, ?_⟩
  · filter_upwards [hint, (line_sharp_risk h).2.2.2.eventually_lt_const
      (show lineLimit f < lineLimit f + η / 4 by linarith),
      hlim.eventually_lt_const (show 0 < η / 4 by positivity)] with n h1 h2 h3
    linarith [h1.2]
  filter_upwards [ev, he] with n hn hEn
  obtain ⟨-, i2, -, i4⟩ := hS n hn
  obtain ⟨-, h1, -, hT, -⟩ := hn
  have hb0 : 0 < β n := by linarith
  filter_upwards [i4, hEn] with X hX hE B hB
  have k := hX (s n X) (τ n) B (hs n X) hB
  have hE0 : 0 ≤ ∫ x, (s n X x - deriv f x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hθ : 0 < θ n := by positivity
  have k2 := young4 (a := 8 * (β n / cbrt n) * S n X + 8 * (β n / cbrt n) ^ 4 * J)
    (by have := i2 X; positivity) hE0 hθ
  have k3 : 2 / θ n * ∫ x, (s n X x - deriv f x) ^ 2 ≤ 2 / θ n * E n X := by gcongr
  simp only [U]
  linarith

/-- Slopes from the same sample, with any bounds β n on the bins that are large and do not grow too
fast. -/
theorem line_slope_cap (h : LineH1 f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 volume) {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (he : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∫ x, (s n X x - deriv f x) ^ 2 ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw n (tailLaw f)))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℕ → ℝ, (∀ᶠ n in atTop, β₀ ≤ β n) →
      Tendsto (fun n => β n / cbrt n) atTop (𝓝 0) →
      Tendsto (fun n => β n ^ 4 * ∫ X, E n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) →
      ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n, Measurable fun X => lineLoss f X (B n X)) →
      (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f),
        LineSlopeRat X (β n / cbrt n) (s n X) (τ n) (B n X)) →
      ∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f) - lineLimit f| ≤
          η := by
  obtain ⟨β₀, h0, H⟩ := line_slope_fits h hs he hi hτ hη
  refine ⟨β₀, h0, fun β hβ hw hl B hm hB => ?_⟩
  obtain ⟨U, u1, u2, u3⟩ := H β hβ hw hl
  filter_upwards [u1, u2, u3, hB, (line_sharp_risk h).2.2.2.eventually_const_lt
    (show lineLimit f - η < lineLimit f by linarith)] with n h1 h2 h3 h4 h5
  have h6 : ∀ᵐ X ∂sampleLaw n (tailLaw f), lineLoss f X (B n X) ≤ U n X := by
    filter_upwards [h3, h4] with X hX hX' using hX _ hX'
  have hint : Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) :=
    h1.mono' (hm n).aestronglyMeasurable (h6.mono fun X hX => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (lineLoss_nonneg _ _ _)])
  refine ⟨hint, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left (integral_mono_ae (lineOracle_integrable h n) hint
      (h4.mono fun X hX => lineOracle_le f hX.1.1)) (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
    linarith
  · have := mul_le_mul_of_nonneg_left (integral_mono_ae hint h1 h6)
      (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
    linarith

/-- **On the line a consistent slope is enough.** For every η > 0 and every large bound β, any rule
that picks a minimizer has, for large n, scaled risk within η of the limit of the oracle risk. -/
theorem line_slope_sharp (h : LineH1 f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 volume) {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (he : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∫ x, (s n X x - deriv f x) ^ 2 ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw n (tailLaw f)))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, Measurable fun X => lineLoss f X (B n X)) →
      (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f),
        LineSlopeRat X (β / cbrt n) (s n X) (τ n) (B n X)) →
      ∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f) - lineLimit f| ≤
          η := by
  obtain ⟨β₀, h0, H⟩ := line_slope_cap h hs he hi hτ hη
  exact ⟨β₀, h0, fun β hβ => H (fun _ => β) (Eventually.of_forall fun _ => hβ)
    (tendsto_const_nhds.div_atTop FrequencyRule.cbrt_tendsto)
    (by simpa using hl.const_mul (β ^ 4))⟩

/-- **A growing cap gives the exact limit.** -/
theorem line_slope_sharp_grow (h : LineH1 f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 volume) {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (he : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∫ x, (s n X x - deriv f x) ^ 2 ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw n (tailLaw f)))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (hw : Tendsto (fun n => β n / cbrt n) atTop (𝓝 0))
    (hl : Tendsto (fun n => β n ^ 4 * ∫ X, E n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => lineLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f),
      LineSlopeRat X (β n / cbrt n) (s n X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
        atTop (𝓝 (lineLimit f)) := by
  have key {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f) - lineLimit f| ≤
          η := by
    obtain ⟨β₀, -, H⟩ := line_slope_cap h hs he hi hτ hη
    exact H β (hβ.eventually_ge_atTop β₀) hw hl B hm hB
  refine ⟨(key one_pos).mono fun n hn => hn.1, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (key (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hN n hn).2.trans_lt (half_lt_self hε)

/-- Every null sequence leaves room for a growing cap with bins that still get short. -/
theorem exists_cap {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0)) (h0 : ∀ᶠ n in atTop, 0 ≤ m n) :
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧ (∀ n, 0 < β n) ∧
      Tendsto (fun n => β n / cbrt n) atTop (𝓝 0) ∧
      Tendsto (fun n => β n ^ 4 * m n) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => 1 / cbrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop FrequencyRule.cbrt_tendsto
  have hs : Tendsto (fun n => m n + 1 / cbrt n) atTop (𝓝 0) := by simpa using hm.add hc
  have hp := FrequencyRule.cbrt_tendsto.eventually_gt_atTop 0
  obtain ⟨β, h1, h2⟩ := SlopeRule.exists_grow hs (by
    filter_upwards [h0, hp] with n a b; positivity)
  have h3 : ∀ᶠ n in atTop, max (β n) 1 = β n := by
    filter_upwards [h1.eventually_ge_atTop 1] with n hn using max_eq_left hn
  refine ⟨fun n => max (β n) 1, h1.congr' (h3.mono fun n hn => hn.symm),
    fun n => lt_max_of_lt_right one_pos, ?_, ?_⟩
  · refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [hp] with n b
      exact div_nonneg (zero_le_one.trans (le_max_right _ _)) b.le
    · filter_upwards [h0, hp, h3, h1.eventually_ge_atTop 1] with n a b c d
      rw [c, mul_add, mul_one_div]
      have h4 : β n / cbrt n ≤ β n ^ 4 / cbrt n := by
        gcongr; exact le_self_pow₀ d (by norm_num)
      have h5 : 0 ≤ β n ^ 4 * m n := by positivity
      linarith
  · refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [h0] with n a; positivity
    · filter_upwards [h0, hp, h3] with n a b c
      rw [c]
      have : 0 ≤ 1 / cbrt n := by positivity
      gcongr; linarith

end OracleCount.LineSlope
