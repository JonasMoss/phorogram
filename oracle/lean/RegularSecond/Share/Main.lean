module

public import RegularSecond.Share.Place
public import RegularSecond.Noise.Main

/-! # One number describes a rule for equal bins

Theorem 1 of `oracle/notes/regular-ranking.md` on [0,1]. A rule minimizes a score over the menu of
numbers of bins. If the score is a term free of m, plus a positive multiple of the mean loss, plus a
local form, plus a small remainder, then its gain over the best fixed number is the share ρ times
the gain of hindsight. Here ρ is the covariance of the noise of the score with the noise of the
loss, over the product of the standard deviations, after removing what all m near the best share:
$\rho=(a_0-a_1)/\sigma$ with $\sigma$ = `formSize`. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- A score for m bins, computed from the sample. -/
abbrev Score := ∀ {n : ℕ}, ℕ → (Fin n → ℝ) → ℝ

/-- Every minimizer over the menu has the share ρ:
$(R^*-L_{\hat m})/\gamma_n\to\rho$ in probability. -/
def HasShare (f f' : ℝ → ℝ) (score : Score) (ρ : ℝ) : Prop :=
  ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
    (∀ k ∈ menu n, score m X ≤ score k X) ∧
    ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - ρ|}) atTop (𝓝 0)

/-- The share of a score whose noise is the local form with weights a and v. -/
def noiseShare (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : ℝ := (a 0 - a 1) / formSize f f' K a v

/-- **The hypothesis on the score.** With probability tending to one, for all m in the menu,
score = c + α M°(m) + Z(m) + R(m). Here c may depend on the sample but not on m, M° is the leading
mean loss `smoothRisk` with excess `gap` over its minimum, $\alpha_0\le\alpha_n=n^{o(1)}$, Z is the
local form, and the remainder R satisfies (R1) and (R2). -/
structure LocalScore (f f' : ℝ → ℝ) (score : Score) (K : ℕ) (a : ℕ → ℝ) (v : ℝ)
    (c : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) (α : ℕ → ℝ) (R : Score) : Prop where
  lags : ∀ l, K < l → a l = 0
  noisy : 0 < formSize f f' K a v
  slope : ∃ α₀ > (0:ℝ), ∀ᶠ n : ℕ in atTop, α₀ ≤ α n
  slow : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, α n ≤ (n:ℝ) ^ ε
  split : Likely f fun n X => ∀ m ∈ menu n,
    score m X = c X + α n * smoothRisk f' n m + form K a v f m X + R m X
  /-- (R1) -/
  rest : ∀ κ > (0:ℝ), Likely f fun n X => ∀ m ∈ menu n, |R m X| ≤ κ * (α n * smoothRisk f' n m)
  /-- (R2) -/
  close : ∀ θ > (0:ℝ), Likely f fun n X => ∀ m, CloseTo f' n m →
    |R m X| ≤ θ * (α n * gap f' n m + unitScale f f' n)

variable {f f' : ℝ → ℝ} {score R : Score} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}
  {c : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {α : ℕ → ℝ}

/-- **One number describes a rule.** -/
theorem share_law (hf : UnitDensity f f') (h : LocalScore f f' (@score) K a v (@c) α (@R)) :
    HasShare f f' (@score) (noiseShare f f' K a v) := by
  intro ε hε
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hN := noise_facts
  obtain ⟨α₀, hα₀, hslope⟩ := h.slope
  have hσ := h.noisy
  set σ := formSize f f' K a v with hσ'
  set b := a 0 - a 1 with hb
  have F (u w : ℝ) := (hN f f' hf).2 K (mixWeights u w a) (u * v) (mixWeights_zero h.lags u w)
  have F0 := (hN f f' hf).2 K a v h.lags
  have FD := (hN f f' hf).2 0 lossWeights 0 lossWeights_zero
  -- the constants
  set t := σ * ε / 2 with ht
  have ht0 : 0 < t := by positivity
  set δ := ε / (4 * (30 / t + 30 / α₀ + 10)) with hδ
  have hδ0 : 0 < δ := by positivity
  set θ := min (1 / 2) (δ / 8) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ2 : θ ≤ δ / 8 := min_le_right _ _
  obtain ⟨C, hC, hR⟩ := hf.risk_expansion
  obtain ⟨B', hB', hE⟩ := near_error hA hC
  obtain ⟨η₁, p1, h1⟩ := upper_mix hf.toUnitH1 (F (-1) 0).upper hδ0
  obtain ⟨η₂, p2, h2⟩ := upper_mix hf.toUnitH1 (F (-1) t).upper hδ0
  obtain ⟨η₃, p3, h3⟩ := upper_mix hf.toUnitH1 (F (-1) (-t)).upper hδ0
  obtain ⟨η₄, p4, h4⟩ := lower_mix hf.toUnitH1 (F (-1) 0).lower hδ0
  obtain ⟨η₅, p5, h5⟩ := mean_loss FD.mean hδ0
  obtain ⟨η, q0, q1, q2, q3, q4, q5, q6⟩ : ∃ η > (0:ℝ), η < 1 / 4 ∧ η < η₁ ∧ η < η₂ ∧ η < η₃ ∧
      η < η₄ ∧ η < η₅ := by
    refine ⟨min (1 / 4) (min η₁ (min η₂ (min η₃ (min η₄ η₅)))) / 2, by positivity, ?_⟩
    have hp : 0 < min (1 / 4) (min η₁ (min η₂ (min η₃ (min η₄ η₅)))) := by positivity
    have := half_lt_self hp
    simp only [lt_min_iff] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  have hκ : 0 < α₀ / 120 := by positivity
  have L := ((((likely_inside hf.toUnitH1).and h.split).and
      ((h.rest (1 / 120) (by norm_num)).and (h.close θ hθ0))).and
      ((F0.menu.likely hA hκ).and (near_likely F0.near q0))).and
    (((h1 η ⟨q0, q2⟩).and (h2 η ⟨q0, q3⟩)).and
      ((h3 η ⟨q0, q4⟩).and ((h4 η ⟨q0, q5⟩).and (h5 η ⟨q0, q6⟩))))
  suffices H : Likely f fun n X => ¬ ∃ m ∈ menu n, (∀ k ∈ menu n, score m X ≤ score k X) ∧
      ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - noiseShare f f' K a v| by
    simpa only [Likely, not_not] using H
  refine L.mono ?_
  filter_upwards [hE, near_menu hA, window_near hA q1,
    Share.inner_price hf.toUnitH1 h.slow q0 q1 (by positivity : 0 < δ / 8),
    Share.place hf.toUnitH1 hα₀ q0, hslope, eventually_ge_atTop 1, unitScale_pos hf.toUnitH1,
    small_scale hf.toUnitH1 B' hδ0, unitRisk_near hf hδ0]
    with n e1 e2 e3 e4 e5 e6 e7 hγ s2 s3 X hX
  obtain ⟨⟨⟨⟨x0, x1⟩, x2, x3⟩, x4, x5⟩, ⟨y1, y2⟩, y3, y4, y5⟩ := hX
  rintro ⟨m, hm, hmin, hbad⟩
  have hα : 0 < α n := hα₀.trans_le e6
  have hmin' (k : ℕ) (hk : k ∈ menu n) : α n * smoothRisk f' n m + form K a v f m X + R m X ≤
      α n * smoothRisk f' n k + form K a v f k X + R k X := by
    have := hmin k hk
    rw [x1 m hm, x1 k hk] at this
    linarith
  have gp (j : ℕ) (hj : CloseTo f' n j) : 0 ≤ gap f' n j :=
    gap_nonneg hA e7 (Nat.cast_pos.mpr (hj.pos hA e7) : (0:ℝ) < j)
  have w1 : m ∈ window f' η n := e5 (α n) (fun j => form K a v f j X) (fun j => R j X) e6 x4 x2 x5
    (fun j hj => (x3 j hj).trans (mul_le_mul_of_nonneg_right hθ1
      (add_nonneg (mul_nonneg hα.le (gp j hj)) hγ.le))) m hm hmin'
  obtain ⟨k, hk, y4⟩ := y4
  obtain ⟨hk', g1⟩ := e4 k hk
  have cm := e3 m w1
  have ck := e3 k hk'
  have hm0 := cm.pos hA e7
  have w3 := hmin' k (e2 k ck)
  have r1 := (abs_le.mp (x3 m cm)).1
  have r2 := (abs_le.mp (x3 k ck)).2
  have y1 := y1 m w1
  have y2 := y2 m w1
  have y3 := y3 m w1
  have g0 := gp m cm
  have g2 := gp k ck
  set γ := unitScale f f' n
  set Zb := windowMean f' η n fun k => form K a v f k X
  set Db := windowMean f' η n fun k => quadPart 0 lossWeights f k X
  have ek : smoothRisk f' n k = floorRisk f' n + gap f' n k := by rw [gap]; ring
  have em : smoothRisk f' n m = floorRisk f' n + gap f' n m := by rw [gap]; ring
  have sq1 : √((-1) ^ 2 * σ ^ 2 + (2 * (-1) * 0 * b + 0 ^ 2)) = σ := by
    rw [show (-1) ^ 2 * σ ^ 2 + (2 * (-1) * 0 * b + 0 ^ 2) = σ ^ 2 by ring, Real.sqrt_sq hσ.le]
  have sq2 : (-1) ^ 2 * σ ^ 2 + (2 * (-1) * t * b + t ^ 2) = σ ^ 2 + (-(2 * t * b) + t ^ 2) := by ring
  have sq3 : (-1) ^ 2 * σ ^ 2 + (2 * (-1) * -t * b + (-t) ^ 2) = σ ^ 2 + (2 * t * b + t ^ 2) := by ring
  rw [sq1] at y1 y4
  rw [sq2] at y2
  rw [sq3] at y3
  -- the slope in R takes at most half of the excess
  have u0 : 0 ≤ α n * gap f' n m := mul_nonneg hα.le g0
  have u1 := mul_le_mul_of_nonneg_right hθ1 u0
  have u2 := mul_le_mul_of_nonneg_right hθ1 (mul_nonneg hα.le g2)
  have u3 := mul_le_mul_of_nonneg_right hθ2 hγ.le
  have hδγ : 0 < δ * γ := by positivity
  rw [ek, em] at w3
  obtain ⟨E1, E2⟩ := ellipse (σ := σ) (c := b) (t := t) (ε := δ) (γ := γ)
    (z := -(form K a v f m X - Zb)) (zs := -(form K a v f k X - Zb))
    (d := quadPart 0 lossWeights f m X - Db) (G := 1 / 2 * (α n * gap f' n m)) hσ ht0
    (first_le_formSize hf.toUnitH1 K a v) (by positivity) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hγ
  have hG : gap f' n m ≤ 6 * δ / α₀ * γ := by
    have := mul_le_mul_of_nonneg_right e6 g0
    rw [div_mul_eq_mul_div, le_div_iff₀ hα₀]; linarith
  have R1 := abs_le.mp (hR n m e7 hm0)
  have R2 := e1 m cm
  have R3 : (0:ℝ) ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  have hloss := lossAt_split hf.toUnitH1 hm0 e7 x0
  have U := abs_le.mp s3
  have V := abs_le.mp y5
  have E3 := abs_le.mp E2
  refine absurd hbad (not_lt.mpr ?_)
  change |_ - b / σ| ≤ ε
  have hfin : t / (2 * σ) + 3 * δ / t + 6 * δ / α₀ + 4 * δ ≤ ε := by
    have k1 : t / (2 * σ) = ε / 4 := by rw [ht]; field_simp; norm_num
    have k2 : δ * (30 / t + 30 / α₀ + 10) = ε / 4 := by rw [hδ]; field_simp
    have k3 : 0 ≤ δ * (27 / t + 24 / α₀ + 6) := by positivity
    have k4 : 3 * δ / t + 6 * δ / α₀ + 4 * δ =
        δ * (30 / t + 30 / α₀ + 10) - δ * (27 / t + 24 / α₀ + 6) := by ring
    linarith
  have hfin' := mul_le_mul_of_nonneg_right hfin hγ.le
  have ex : (unitRisk f n - lossAt f m X) / γ - b / σ =
      (unitRisk f n - lossAt f m X - b / σ * γ) / γ := by field_simp
  rw [ex, abs_div, abs_of_pos hγ, div_le_iff₀ hγ, hloss, abs_le]
  have hpos : 0 ≤ 6 * δ / α₀ * γ := by positivity
  constructor <;> linarith

end OracleCount.RegularSecond
