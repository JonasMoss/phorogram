module

public import RegularSecond.LineSpline.Noise
public import RegularSecond.LineFormula.UpperRate

/-! # The noise over few integers: transfer to the sample -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Formula (lev lev_nonneg)
open OracleCount.RegularSecond.LineFormula
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {Ω : Set ℝ} {f f' : ℝ → ℝ}

/-- A small change of the partial sums does not lift a statistic that is far below 0. -/
theorem heavy_move {n : ℕ} {l D x y : ℝ} {P : Finset ℝ} {G : ℝ × ℝ} (hf : WeakDensity f)
    (hG : Cut f n l P G) (hl : 0 < l) (hx : 0 ≤ x) {θ : ℝ} (hθ : 0 < θ) {z z' : P → ℝ}
    (hz : ∀ s, |z s - z' s| ≤ D) (hzx : x + y < -heavyS f n l P G z)
    (hy : θ * (1 / (n ^ 2 * G.1) * n) + (1 / θ + 1) * (4 * D ^ 2) * (1 / (n ^ 2 * G.1) * (n / l)) ≤ y) :
    x < -heavyS f n l P G z' := by
  have hp : IsProbabilityMeasure (Upper.dlaw f) := hf.isProbability
  have hh := hG.1
  have h1 := Fam.stat_close (ν := Upper.dlaw f) (n := n) hG.good (c := 1 / (n ^ 2 * G.1)) (l := l)
    (fun _ _ => le_rfl) hl (by positivity) (fun j hj => (mem_heavyF hf hl hh).mp hj)
    (z := z') (z' := z) hθ fun s => by rw [abs_sub_comm]; exact hz s
  change |heavyS f n l P G z' - heavyS f n l P G z| ≤ θ * (heavyS f n l P G z + _) + _ at h1
  have h2 := (abs_le.mp h1).2
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have h3 : θ * heavyS f n l P G z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (by linarith)
  linarith

/-- **The noise over few integers near m₀.** -/
theorem noise_upper_rate (a : ℕ → ℝ) : ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' → ∀ ε > (0:ℝ),
  ∃ T : ℕ, 0 < T ∧ ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ m ∈ S, T * |(m:ℝ) - lineCount f' n| ≤ lineCount f' n) →
    sampleLaw f n {X | ∃ m ∈ S, (lev (lineCount f' n) S.card + ε) * lineScale f f' n <
      risk f n (1/m) (a m) - loss f (1/m) (a m) X} ≤ ENNReal.ofReal ((n:ℝ)^(-α)) := by
  classical
  intro Ω hΩ f f' hf ε hε
  have hw := LineH1.weak hΩ hf
  have hp : IsProbabilityMeasure (Upper.dlaw f) := hw.isProbability
  have hna : NullSingletonClass (Upper.dlaw f) := by unfold Upper.dlaw; infer_instance
  obtain ⟨ω, hω, hω1, T₀, hT₀, K, hK, α, hα, hG⟩ := hf.gauss_upper_rate hΩ (show 0 < ε / 4 by positivity)
  obtain ⟨C, c, hC, hc, hcp⟩ := couple
  obtain ⟨K₁, hK₁, hL⟩ := light_tail_at hw
  let δ := min α 1
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨⌈1 / ω⌉₊ + 2, by omega, δ / 2, half_pos hd, ?_⟩
  filter_upwards [hG, sizes hΩ hf (C := C + 1 / c) hε hK₁,
    LineH1.absorb_power (C + 2) hd] with n h1 Z h2 S hS
  have hn := Z.pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set R := ∫ x, f x ^ 2
  have hR : 0 ≤ R := integral_nonneg fun _ => sq_nonneg _
  set b := lineCount f' n
  set γ := lineScale f f' n
  have hb2 := Z.two
  have hγ := Z.scale
  have hb0 : 0 < b := by linarith
  set l := b ^ (5 / 4 : ℝ) with hl
  have hl0 : 0 < l := by positivity
  have hprob := hw.isProbability_sample n
  have hwin (m : ℕ) (hm : m ∈ S) : |(m:ℝ) - b| ≤ ω * b ∧ |(m:ℝ) - b| ≤ b / 2 := by
    have h3 := hS m hm
    push_cast at h3
    have h4 := Nat.le_ceil (1 / ω)
    have h0 := abs_nonneg ((m:ℝ) - b)
    constructor
    · have : 1 / ω * |(m:ℝ) - b| ≤ b := by nlinarith
      rwa [one_div, inv_mul_le_iff₀ hω] at this
    · have : (0:ℝ) ≤ ⌈1 / ω⌉₊ := Nat.cast_nonneg _
      nlinarith
  have hpos (m : ℕ) (hm : m ∈ S) : (0:ℝ) < m := by linarith [(abs_le.mp (hwin m hm).2).1]
  have hle (m : ℕ) (hm : m ∈ S) : (m:ℝ) ≤ 2 * b := by linarith [(abs_le.mp (hwin m hm).2).2]
  have hcard : (S.card : ℝ) ≤ 2 * b := by
    have h3 : S ⊆ Finset.Icc 1 ⌊2 * b⌋₊ := fun m hm => Finset.mem_Icc.mpr
      ⟨by have := hpos m hm; exact_mod_cast this, Nat.le_floor (hle m hm)⟩
    have h4 := Finset.card_le_card h3
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h4
    exact (Nat.cast_le.mpr h4).trans (Nat.floor_le (by positivity))
  -- the grids and their cut points
  let G (m : ℕ) : ℝ × ℝ := (1 / (m:ℝ), a m)
  set Q := S.image G with hQ
  have hinj : Set.InjOn G S := fun m hm k hk h => by
    have := congrArg (fun x : ℝ × ℝ => 1 / x.1) h
    simp only [G, one_div_one_div] at this
    exact_mod_cast this
  have hQc : Q.card = S.card := Finset.card_image_of_injOn hinj
  obtain ⟨P, hP⟩ := exists_cut f n l (Q ∪ (Finset.range K).image (refG f' T₀ n)) (by
    intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      exact one_div_pos.mpr (hpos m hm)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      change 0 < 1 / (b + 2 * T₀ * k)
      positivity)
  have hPQ (m : ℕ) (hm : m ∈ S) : Cut f n l P (G m) :=
    hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem G hm))
  set L := lev b S.card
  have hL0 : 0 ≤ L := lev_nonneg _ _
  -- the Gaussian bound
  have g1 : (normalLaw (Finset P)).real {w | ∃ g ∈ Q, (L + ε / 4) * γ <
      -gForm (matG f n l P g) 0 w} ≤ (n:ℝ)^(-α) := by
    have := h1 l hl0 (by
      rw [hl, sqrt_eq_rpow, ← rpow_one_add' hb0.le (by norm_num)]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) P
      (fun k hk => hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))))
      Q (fun g hg => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hg
        refine ⟨⟨one_div_pos.mpr (hpos m hm), ?_⟩, hPQ m hm⟩
        simp only [G, one_div_one_div]
        exact (hwin m hm).1) (by rw [hQc]; nlinarith)
    rwa [hQc] at this
  -- the events
  set E : Set (P → ℝ) := {z | ∃ g ∈ Q, (L + ε / 2) * γ + ε / 4 * γ < -heavyS f n l P g z}
  set E' : Set (P → ℝ) := {z | ∃ g ∈ Q, (L + ε / 4) * γ < -heavyS f n l P g z}
  have hmE (r : ℝ) : MeasurableSet {z : P → ℝ | ∃ g ∈ Q, r < -heavyS f n l P g z} := by
    have : {z : P → ℝ | ∃ g ∈ Q, r < -heavyS f n l P g z} =
        ⋃ g ∈ Q, {z : P → ℝ | r < -heavyS f n l P g z} := by ext z; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun g _ =>
      measurableSet_lt measurable_const (measurable_heavyS f n l P g).neg
  have hθ : 0 < 1 / √b := one_div_pos.mpr (sqrt_pos.mpr hb0)
  have g2 := hcp (Upper.dlaw f) P hn (1 / c * log n) (by have := log_nonneg hn1; positivity) E E'
    (hmE _) (hmE _) (by
      rintro z ⟨g, hg, hz⟩ H hH
      refine ⟨g, hg, ?_⟩
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hg
      have hm0 := hpos m hm
      refine lt_of_le_of_lt (b := (L + ε / 2) * γ) (by gcongr; linarith) ?_
      refine heavy_move hw (hPQ m hm) hl0 (by positivity) hθ (D := (C + 1 / c) * log n)
        (fun s => (hH s).trans_eq (by ring)) hz (le_trans ?_ Z.heavy)
      have e1 : 1 / ((n:ℝ) ^ 2 * (G m).1) * n = m / n := by simp only [G]; field_simp
      have e2 : 1 / ((n:ℝ) ^ 2 * (G m).1) * (n / l) = m / n / l := by simp only [G]; field_simp
      have e3 : 2 * √b / n = 1 / √b * (2 * b / n) := by
        have := sqrt_pos.mpr hb0
        field_simp; rw [sq_sqrt hb0.le]
      rw [e1, e2, one_div_one_div, e3]
      have := hle m hm
      gcongr)
  have g3 : C * exp (-c * (1 / c * log n)) = C / n := by
    rw [show -c * (1 / c * log n) = -log n by field_simp, exp_neg, exp_log hn']; ring
  have g4 : gcd' (Upper.dlaw f) P n ⁻¹' E' = {w | ∃ g ∈ Q, (L + ε / 4) * γ <
      -gForm (matG f n l P g) 0 w} := by
    ext w
    refine exists_congr fun g => and_congr_right fun hg => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hg
    have := Fam.gForm_gA (Upper.dlaw f) n (hPQ m hm).good w
    change _ < _ ↔ _ < -gForm ((gridFam f n l (G m).1 (G m).2).gA (Upper.dlaw f) P n) 0 w
    rw [this]; rfl
  rw [g3, g4] at g2
  -- the light bins
  set t := ε / 8 * γ * (n ^ 2 / (2 * b)) with ht
  let B (m : ℕ) : Set (Fin n → ℝ) := {X | LineFormula.rest f (1 / m) (a m) (heavyF f n l (1 / m) (a m)) X <
    -((t + 1 + n * (1 / m) * R) / (n ^ 2 * (1 / m)))}
  have g5 : (sampleLaw f n).real (⋃ m ∈ S, B m) ≤ 1 / n := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun (m : ℕ) hm =>
      hL n (1 / (m:ℝ)) (a m) l t hn (one_div_pos.mpr (hpos m hm)) hl0 (by positivity)).trans ?_)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans Z.tail
  -- together
  have hsub : {X : Fin n → ℝ | ∃ m ∈ S, (L + ε) * γ < risk f n (1/m) (a m) - loss f (1/m) (a m) X} ⊆
      {X | ecd (Upper.dlaw f) P X ∈ E} ∪ ⋃ m ∈ S, B m := by
    rintro X ⟨m, hm, hX⟩
    have hm0 := hpos m hm
    by_cases hB : X ∈ B m
    · exact .inr (mem_biUnion hm hB)
    refine .inl ⟨G m, Finset.mem_image_of_mem G hm, ?_⟩
    have k1 : -((t + 1 + n * (1 / m) * R) / ((n:ℝ) ^ 2 * (1 / m))) ≤
        LineFormula.rest f (1 / m) (a m) (heavyF f n l (1 / m) (a m)) X := not_lt.mp hB
    have k2 : loss f (1/m) (a m) X - risk f n (1/m) (a m) = heavyS f n l P (G m) (ecd (Upper.dlaw f) P X) +
        LineFormula.rest f (1 / m) (a m) (heavyF f n l (1 / m) (a m)) X :=
      loss_split (one_div_pos.mpr hm0) (hPQ m hm).2 X
    have k3 : (t + 1 + n * (1 / m) * R) / ((n:ℝ) ^ 2 * (1 / m)) ≤ ε / 4 * γ := by
      have hmb := hle m hm
      have e1 : (t + 1 + n * (1 / m) * R) / ((n:ℝ) ^ 2 * (1 / m)) =
          ε / 8 * γ * (m / (2 * b)) + m / n ^ 2 + R / n := by rw [ht]; field_simp
      have e2 : ε / 8 * γ * (m / (2 * b)) ≤ ε / 8 * γ * 1 := by
        gcongr; rwa [div_le_one (by positivity)]
      have hsb : 1 ≤ √b := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt (by linarith)
      have e3 : (m:ℝ) / n ^ 2 ≤ √b / n := by
        rw [div_le_div_iff₀ (by positivity) hn']
        have : (m:ℝ) ≤ n := hmb.trans Z.num
        calc (m:ℝ) * n ≤ n * n := by gcongr
          _ = 1 * n ^ 2 := by ring
          _ ≤ _ := by gcongr
      have e4 : R / n ≤ R * (√b / n) := by
        rw [mul_div_assoc']; gcongr; exact le_mul_of_one_le_right hR hsb
      have := Z.mean
      rw [e1]; linarith
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have g6 : sampleLaw f n (⋃ m ∈ S, B m) ≤ ENNReal.ofReal (1 / n) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal g5
  have g7 : normalLaw (Finset P) {w | ∃ g ∈ Q, (L + ε / 4) * γ <
      -gForm (matG f n l P g) 0 w} ≤ ENNReal.ofReal ((n:ℝ)^(-α)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal g1
  have hi : 1 / (n:ℝ) ≤ (n:ℝ)^(-δ) := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _))
  have ha : (n:ℝ)^(-α) ≤ (n:ℝ)^(-δ) :=
    rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
  calc _ ≤ (ENNReal.ofReal (C / n) + ENNReal.ofReal ((n:ℝ)^(-α))) + ENNReal.ofReal (1 / n) :=
        add_le_add (g2.trans (add_le_add le_rfl g7)) g6
    _ = ENNReal.ofReal (C / n + (n:ℝ)^(-α) + 1 / n) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_trans (by
      rw [show C / n = C * (1 / n) by ring]
      linarith [mul_le_mul_of_nonneg_left hi hC]) h2)

theorem noise_upper_at (a : ℕ → ℝ) : ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' → ∀ ε > (0:ℝ),
  ∃ T : ℕ, 0 < T ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ m ∈ S, T * |(m:ℝ) - lineCount f' n| ≤ lineCount f' n) →
    sampleLaw f n {X | ∃ m ∈ S, (lev (lineCount f' n) S.card + ε) * lineScale f f' n <
      risk f n (1/m) (a m) - loss f (1/m) (a m) X} ≤ ENNReal.ofReal ε := by
  intro Ω hΩ f f' hf ε hε
  obtain ⟨T,hT,α,hα,h⟩ := noise_upper_rate a Ω hΩ f f' hf ε hε
  refine ⟨T,hT,?_⟩
  filter_upwards [h, ((tendsto_rpow_neg_atTop hα).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const hε] with n hn he S hS
  exact (hn S hS).trans (ENNReal.ofReal_le_ofReal he)

theorem noise_upper_line : NoiseUpperLine := noise_upper_at (fun _ => 0)

end OracleCount.RegularSecond.LineSpline
