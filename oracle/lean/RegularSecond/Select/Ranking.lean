module

public import RegularSecond.Select.Likely

/-! # The ranking of lag rules, from the noise statement

With z = -Z and d = D at the chosen grid (window averages removed), z nearly attains its maximum
σγ, while z ± td is at most the size of -Z ± tD. This fixes d. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- The upper bound for the form uZ+wD. -/
theorem upper_mix (hf : UnitH1 f f') {K : ℕ} {a : ℕ → ℝ} {v : ℝ} {u w : ℝ}
    (h : WindowUpper f f' K (mixWeights u w a) (u * v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > (0:ℝ), ∀ η ∈ Ioo 0 η₀, Likely f fun n X => ∀ m ∈ window f' η n,
      u * (form K a v f m X - windowMean f' η n fun k => form K a v f k X) +
        w * (quadPart 0 lossWeights f m X - windowMean f' η n fun k => quadPart 0 lossWeights f k X) ≤
      (√(u ^ 2 * formSize f f' K a v ^ 2 + (2 * u * w * (a 0 - a 1) + w ^ 2)) + ε) *
        unitScale f f' n := by
  obtain ⟨η₀, h0, h1⟩ := h ε hε
  refine ⟨η₀, h0, fun η hη => ?_⟩
  have h2 : Likely f fun n X => ¬ ∃ m ∈ window f' η n,
      (formSize f f' K (mixWeights u w a) (u * v) + ε) * unitScale f f' n <
        form K (mixWeights u w a) (u * v) f m X -
          windowMean f' η n fun k => form K (mixWeights u w a) (u * v) f k X := by
    simpa only [Likely, not_not] using h1 η hη
  refine h2.mono (.of_forall fun n X hX m hm => ?_)
  by_contra hcon
  refine hX ⟨m, hm, ?_⟩
  simp only [form_mix, windowMean_mix, formSize_mix hf]
  rw [not_le] at hcon
  linarith

/-- The lower bound for the form uZ+wD. -/
theorem lower_mix (hf : UnitH1 f f') {K : ℕ} {a : ℕ → ℝ} {v : ℝ} {u w : ℝ}
    (h : WindowLower f f' K (mixWeights u w a) (u * v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > (0:ℝ), ∀ η ∈ Ioo 0 η₀, Likely f fun n X => ∃ m ∈ window f' (-η) n,
      (√(u ^ 2 * formSize f f' K a v ^ 2 + (2 * u * w * (a 0 - a 1) + w ^ 2)) - ε) *
        unitScale f f' n ≤
      u * (form K a v f m X - windowMean f' η n fun k => form K a v f k X) +
        w * (quadPart 0 lossWeights f m X -
          windowMean f' η n fun k => quadPart 0 lossWeights f k X) := by
  obtain ⟨η₀, h0, h1⟩ := h ε hε
  refine ⟨η₀, h0, fun η hη => ?_⟩
  refine Likely.mono (P := fun n X => ¬ ∀ m ∈ window f' (-η) n,
    form K (mixWeights u w a) (u * v) f m X -
      windowMean f' η n (fun k => form K (mixWeights u w a) (u * v) f k X) <
      (formSize f f' K (mixWeights u w a) (u * v) - ε) * unitScale f f' n)
    (by simpa only [Likely, not_not] using h1 η hη) (.of_forall fun n X hX => ?_)
  push Not at hX
  obtain ⟨m, hm, hX⟩ := hX
  refine ⟨m, hm, ?_⟩
  simp only [form_mix, windowMean_mix, formSize_mix hf] at hX
  linarith

/-- Small window averages of the loss noise. -/
theorem mean_loss (h : MeanSmall f f' 0 lossWeights 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > (0:ℝ), ∀ η ∈ Ioo 0 η₀, Likely f fun n X =>
      |windowMean f' η n fun k => quadPart 0 lossWeights f k X| ≤ ε * unitScale f f' n := by
  obtain ⟨η₀, h0, h1⟩ := h ε hε
  refine ⟨η₀, h0, fun η hη => ?_⟩
  simpa only [Likely, not_le, form, zero_mul, add_zero] using h1 η hη

theorem near_likely {K : ℕ} {a : ℕ → ℝ} {v : ℝ} (h : NearSmall f f' K a v) {η : ℝ} (hη : 0 < η) :
    Likely f fun n X => ∀ m, CloseTo f' n m → |form K a v f m X| ≤ bestCount f' n ^ (1 / 2 + η) / n := by
  refine Likely.mono (P := fun n X => ¬ ∃ m : ℕ, |m - bestCount f' n| ≤ bestCount f' n / 2 ∧
    bestCount f' n ^ (1 / 2 + η) / n < |form K a v f m X|)
    (by simpa only [Likely, not_not] using h η hη) (.of_forall fun n X hX m hm => ?_)
  by_contra hcon
  exact hX ⟨m, hm, not_le.mp hcon⟩

theorem lossWeights_zero : ∀ l, 0 < l → lossWeights l = 0 := fun l hl => by
  simp [lossWeights, show l ≠ 0 by omega]

/-- The perturbation of α times the leading risk in the criterion. -/
def shake (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (β : ℝ) (X : Fin n → ℝ) (m : ℕ) : ℝ :=
  critMean f K a β n m - (a 0 + β) * smoothRisk f' n m + crossPart K a f m X +
    form K a (2 * lagTotal K a) f m X

/-- Deterministic perturbation of a lag score, as in section 15.2 of
oracle/notes/regular-ranking.md. -/
def shiftedShake (p : ℕ → ℕ → ℝ) (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (β : ℝ)
    (X : Fin n → ℝ) (m : ℕ) : ℝ := shake f f' K a β X m + p n m

/-- The size of the perturbation. -/
theorem shifted_shake_likely (hN : NoiseFacts) (hf : UnitDensity f f') {K : ℕ} {a : ℕ → ℝ} {β : ℝ}
    (hr : LagRule K a β) {p : ℕ → ℕ → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, |p n m| ≤ P / n) : ∃ B : ℝ, 0 < B ∧ ∀ η ∈ Ioo (0:ℝ) (1 / 4), Likely f fun n X =>
      (∀ m ∈ window f' η n, |shiftedShake p f f' K a β X m - form K a (2 * lagTotal K a) f m X| ≤
        B * (√(bestCount f' n) / n)) ∧
      ∀ m ∈ menu n, (∀ k ∈ menu n, lagCrit K a β m X + p n m ≤ lagCrit K a β k X + p n k) →
        m ∈ window f' η n ∧ ∀ k ∈ menu n, (a 0 + β) * smoothRisk f' n m + shiftedShake p f f' K a β X m ≤
          (a 0 + β) * smoothRisk f' n k + shiftedShake p f f' K a β X k := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hα := hr.pos
  obtain ⟨C, hC, hR⟩ := critMean_expansion hf hr
  have hCP := add_pos_of_pos_of_nonneg hC hP
  obtain ⟨B, hB, hE⟩ := near_error hA hCP
  refine ⟨B, hB, fun η hη => ?_⟩
  have F := (hN f f' hf).2 K a (2 * lagTotal K a) hr.lags
  have c1 : Likely f fun n X => ∀ m ∈ menu n, |crossPart K a f m X| ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by
    refine Likely.mono (P := fun n X => ¬ ∃ m ∈ menu n, (n:ℝ) ^ (-(7 / 8) : ℝ) < |crossPart K a f m X|)
      (by simpa only [Likely, not_not] using cross_small hf K a) (.of_forall fun n X hX m hm => ?_)
    by_contra hcon
    exact hX ⟨m, hm, not_le.mp hcon⟩
  have hκ : 0 < (a 0 + β) / 120 := by positivity
  refine (((likely_inside hf.toUnitH1).and c1).and ((F.menu.likely hA hκ).and
    (near_likely F.near (half_pos hη.1)))).mono ?_
  filter_upwards [hp, hE, menu_error hA hCP hκ, near_menu hA, window_near hA hη.2, localize hA hα hη.1,
    menu_ge (by norm_num : (0:ℝ) < 1 / 3) (K + 1), eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop 1,
    (tendsto_bestCount_rpow hA (half_pos hη.1)).eventually_ge_atTop (B + 1)]
    with n ep e1 e2 e3 e4 e5 e6 e7 e8 e9 X hX
  obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hX
  have hKm (m : ℕ) (hm : m ∈ menu n) : K < m := by
    have := e6 m hm
    rw [rpow_zero, mul_one] at this
    have : K + 1 ≤ m := by exact_mod_cast this
    omega
  have d1 (m : ℕ) (hm : m ∈ menu n) : |shiftedShake p f f' K a β X m - form K a (2 * lagTotal K a) f m X| ≤
      (C + P) * (1 / ((m:ℝ) ^ 2 * √m) + 1 / n) + (n:ℝ) ^ (-(7 / 8) : ℝ) := by
    rw [shiftedShake, add_sub_right_comm, shake, add_sub_cancel_right]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (hR n m e7 (hKm m hm)) (x2 m hm))) (ep m hm)).trans ?_)
    have : 0 ≤ P * (1 / ((m:ℝ) ^ 2 * √m)) := by positivity
    rw [div_eq_mul_one_div P]
    linarith
  have d2 (m : ℕ) : |shiftedShake p f f' K a β X m| ≤ |shiftedShake p f f' K a β X m -
      form K a (2 * lagTotal K a) f m X| + |form K a (2 * lagTotal K a) f m X| := by
    simpa using abs_add_le (shiftedShake p f f' K a β X m - form K a (2 * lagTotal K a) f m X)
      (form K a (2 * lagTotal K a) f m X)
  have hcr (m : ℕ) (hm : m ∈ menu n) : lagCrit K a β m X + p n m = critFree f K a X +
      ((a 0 + β) * smoothRisk f' n m + shiftedShake p f f' K a β X m) := by
    rw [lagCrit_split hf.toUnitH1 K a β (by have := hKm m hm; omega) e7 x1, shiftedShake, shake]; ring
  refine ⟨fun m hm => (d1 m (e3 m (e4 m hm))).trans (e1 m (e4 m hm)), fun m hm hmin => ?_⟩
  have hmin' (k : ℕ) (hk : k ∈ menu n) : (a 0 + β) * smoothRisk f' n m + shiftedShake p f f' K a β X m ≤
      (a 0 + β) * smoothRisk f' n k + shiftedShake p f f' K a β X k := by
    have := hmin k hk
    rw [hcr m hm, hcr k hk] at this
    linarith
  refine ⟨e5 (shiftedShake p f f' K a β X) (fun k hk => ?_) (fun k hk => ?_) m hm hmin', hmin'⟩
  · have := d2 k; have := d1 k hk; have := e2 k hk; have := x3 k hk
    have : (a 0 + β) / 60 * smoothRisk f' n k = (a 0 + β) / 120 * smoothRisk f' n k +
      (a 0 + β) / 120 * smoothRisk f' n k := by ring
    linarith
  · have a1 := (d1 k (e3 k hk)).trans (e1 k hk)
    refine (d2 k).trans ((add_le_add a1 (x4 k hk)).trans ?_)
    set M := bestCount f' n
    have hM : 0 < M := by linarith
    rw [mul_div_assoc', ← add_div]
    gcongr
    have : √M ≤ M ^ (1 / 2 + η / 2) := by
      rw [Real.sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le e8 (by linarith [hη.1])
    calc _ ≤ B * M ^ (1 / 2 + η / 2) + M ^ (1 / 2 + η / 2) := by gcongr
      _ = (B + 1) * M ^ (1 / 2 + η / 2) := by ring
      _ ≤ M ^ (η / 2) * M ^ (1 / 2 + η / 2) := by gcongr
      _ = _ := by rw [← rpow_add hM]; congr 1; ring

/-- Adding a deterministic O(1/n) correction on the menu preserves the share. -/
theorem shifted_ranking (hN : NoiseFacts) (hf : UnitDensity f f') {K : ℕ}
    {a : ℕ → ℝ} {β : ℝ} (hr : LagRule K a β) {p : ℕ → ℕ → ℝ} {P : ℝ}
    (hP : 0 ≤ P) (hp : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, |p n m| ≤ P / n)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
      (∀ k ∈ menu n, lagCrit K a β m X + p n m ≤ lagCrit K a β k X + p n k) ∧
      ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - lagShare f f' K a|}) atTop (𝓝 0) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hα := hr.pos
  set α := a 0 + β
  set v := 2 * lagTotal K a with hv
  have hσ := hr.formSize_pos hf.toUnitH1 v
  set σ := formSize f f' K a v
  set c := a 0 - a 1
  have F (u w : ℝ) := (hN f f' hf).2 K (mixWeights u w a) (u * v) (mixWeights_zero hr.lags u w)
  have FD := (hN f f' hf).2 0 lossWeights 0 lossWeights_zero
  -- the constants
  set t := σ * ε / 2 with ht
  have ht0 : 0 < t := by positivity
  set δ := ε / (4 * (30 / t + 30 / α + 10)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨B, hB, hS⟩ := shifted_shake_likely hN hf hr hP hp
  obtain ⟨C, hC, hR⟩ := hf.risk_expansion
  obtain ⟨B', hB', hE⟩ := near_error hA hC
  obtain ⟨η₁, p1, h1⟩ := upper_mix hf.toUnitH1 (F (-1) 0).upper hδ0
  obtain ⟨η₂, p2, h2⟩ := upper_mix hf.toUnitH1 (F (-1) t).upper hδ0
  obtain ⟨η₃, p3, h3⟩ := upper_mix hf.toUnitH1 (F (-1) (-t)).upper hδ0
  obtain ⟨η₄, p4, h4⟩ := lower_mix hf.toUnitH1 (F (-1) 0).lower hδ0
  obtain ⟨η₅, p5, h5⟩ := mean_loss FD.mean hδ0
  obtain ⟨η, q0, q⟩ : ∃ η > (0:ℝ), η < 1 / 4 ∧ η < η₁ ∧ η < η₂ ∧ η < η₃ ∧ η < η₄ ∧ η < η₅ := by
    refine ⟨min (1 / 4) (min η₁ (min η₂ (min η₃ (min η₄ η₅)))) / 2, by positivity, ?_⟩
    have hp : 0 < min (1 / 4) (min η₁ (min η₂ (min η₃ (min η₄ η₅)))) := by positivity
    have := half_lt_self hp
    simp only [lt_min_iff] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
  have L := ((likely_inside hf.toUnitH1).and (hS η ⟨q0, q1⟩)).and (((h1 η ⟨q0, q2⟩).and (h2 η ⟨q0, q3⟩)).and
    ((h3 η ⟨q0, q4⟩).and ((h4 η ⟨q0, q5⟩).and (h5 η ⟨q0, q6⟩))))
  suffices H : Likely f fun n X => ¬ ∃ m ∈ menu n,
      (∀ k ∈ menu n, lagCrit K a β m X + p n m ≤ lagCrit K a β k X + p n k) ∧
      ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - lagShare f f' K a| by
    simpa only [Likely, not_not] using H
  refine L.mono ?_
  filter_upwards [hE, near_menu hA, window_near hA q1, inner_window hA q0 q1, eventually_ge_atTop 1,
    unitScale_pos hf.toUnitH1, small_scale hf.toUnitH1 (2 * B + 4 * α) hδ0, small_scale hf.toUnitH1 B' hδ0,
    unitRisk_near hf hδ0] with n e1 e2 e3 e4 e5 hγ s1 s2 s3 X hX
  obtain ⟨⟨x0, x1, x2⟩, ⟨y1, y2⟩, y3, y4, y5⟩ := hX
  rintro ⟨m, hm, hmin, hbad⟩
  obtain ⟨w1, w2⟩ := x2 m hm hmin
  obtain ⟨k, hk, y4⟩ := y4
  obtain ⟨hk', g1⟩ := e4 k hk
  have hm0 := (e3 m w1).pos hA e5
  have w3 := w2 k (e2 k (e3 k hk'))
  have r1 := abs_le.mp (x1 m w1)
  have r2 := abs_le.mp (x1 k hk')
  have y1 := y1 m w1
  have y2 := y2 m w1
  have y3 := y3 m w1
  set γ := unitScale f f' n
  set Zb := windowMean f' η n fun k => form K a v f k X
  set Db := windowMean f' η n fun k => quadPart 0 lossWeights f k X
  set r := √(bestCount f' n) / n
  have g0 := gap_nonneg hA e5 (Nat.cast_pos.mpr hm0 : (0:ℝ) < m)
  have ek : smoothRisk f' n k = floorRisk f' n + gap f' n k := by rw [gap]; ring
  have em : smoothRisk f' n m = floorRisk f' n + gap f' n m := by rw [gap]; ring
  have sq1 : √((-1) ^ 2 * σ ^ 2 + (2 * (-1) * 0 * c + 0 ^ 2)) = σ := by
    rw [show (-1) ^ 2 * σ ^ 2 + (2 * (-1) * 0 * c + 0 ^ 2) = σ ^ 2 by ring, Real.sqrt_sq hσ.le]
  have sq2 : (-1) ^ 2 * σ ^ 2 + (2 * (-1) * t * c + t ^ 2) = σ ^ 2 + (-(2 * t * c) + t ^ 2) := by ring
  have sq3 : (-1) ^ 2 * σ ^ 2 + (2 * (-1) * -t * c + (-t) ^ 2) = σ ^ 2 + (2 * t * c + t ^ 2) := by ring
  rw [sq1] at y1 y4
  rw [sq2] at y2
  rw [sq3] at y3
  have g2 : α * gap f' n k ≤ α * (4 * r) := mul_le_mul_of_nonneg_left g1 hα.le
  rw [ek, em] at w3
  obtain ⟨E1, E2⟩ := ellipse (σ := σ) (c := c) (t := t) (ε := δ) (γ := γ)
    (z := -(form K a v f m X - Zb)) (zs := -(form K a v f k X - Zb))
    (d := quadPart 0 lossWeights f m X - Db) (G := α * gap f' n m) hσ ht0
    (first_le_formSize hf.toUnitH1 K a v) (by positivity) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hγ
  have hG : gap f' n m ≤ 3 * δ / α * γ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
  have R1 := abs_le.mp (hR n m e5 hm0)
  have R2 := e1 m (e3 m w1)
  have R3 : (0:ℝ) ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  have hloss := lossAt_split hf.toUnitH1 hm0 e5 x0
  have U := abs_le.mp s3
  have V := abs_le.mp y5
  have E3 := abs_le.mp E2
  refine absurd hbad (not_lt.mpr ?_)
  rw [lagShare_eq, ← hv]
  change |_ - c / σ| ≤ ε
  have hfin : t / (2 * σ) + 3 * δ / t + 3 * δ / α + 4 * δ ≤ ε := by
    have k1 : t / (2 * σ) = ε / 4 := by rw [ht]; field_simp; norm_num
    have k2 : δ * (30 / t + 30 / α + 10) = ε / 4 := by rw [hδ]; field_simp
    have k3 : 0 ≤ δ * (27 / t + 27 / α + 6) := by positivity
    have k4 : 3 * δ / t + 3 * δ / α + 4 * δ = δ * (30 / t + 30 / α + 10) - δ * (27 / t + 27 / α + 6) := by
      ring
    linarith
  have hfin' := mul_le_mul_of_nonneg_right hfin hγ.le
  have ex : (unitRisk f n - lossAt f m X) / γ - c / σ =
      (unitRisk f n - lossAt f m X - c / σ * γ) / γ := by field_simp
  rw [ex, abs_div, abs_of_pos hγ, div_le_iff₀ hγ, hloss, abs_le]
  have hpos : 0 ≤ 3 * δ / α * γ := by positivity
  constructor <;> linarith

/-- **The ranking of lag rules**, given the noise statement. -/
theorem ranking_unit_of_noise (hN : NoiseFacts) : RankingUnit := by
  intro f f' K a β hf hr ε hε
  simpa only [add_zero] using shifted_ranking hN hf hr (p := fun _ _ => 0)
    (P := 0) le_rfl (.of_forall fun n m _ => by simp) ε hε

end OracleCount.RegularSecond
