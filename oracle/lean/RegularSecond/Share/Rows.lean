module

public import RegularSecond.Share.Main
public import RegularSecond.Select.Weights
public import RegularSecond.AIC.Ranking
public import RegularSecond.Other.Recovery

/-! # The rules for equal bins as cases of one theorem

Each rule is `share_law` with its own a, v and remainder. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {score score' R : Score} {K : ℕ} {a : ℕ → ℝ} {v ρ : ℝ}
  {c : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {α : ℕ → ℝ}

/-! ## Ways to check the hypothesis -/

/-- The size of the error terms in the expansions of the means under (S). -/
def errorSize (C : ℝ) (n m : ℕ) : ℝ := C * (1 / ((m:ℝ) ^ 2 * √m) + 1 / n) + (n:ℝ) ^ (-(7 / 8) : ℝ)

/-- A remainder of this size satisfies (R1) and (R2). -/
theorem small_rest (hf : UnitH1 f f') {C α₀ : ℝ} (hC : 0 < C) (hα₀ : 0 < α₀)
    (hα : ∀ᶠ n : ℕ in atTop, α₀ ≤ α n)
    (hR : Likely f fun n X => ∀ m ∈ menu n, |R m X| ≤ errorSize C n m) :
    (∀ κ > (0:ℝ), Likely f fun n X => ∀ m ∈ menu n, |R m X| ≤ κ * (α n * smoothRisk f' n m)) ∧
    ∀ θ > (0:ℝ), Likely f fun n X => ∀ m, CloseTo f' n m →
      |R m X| ≤ θ * (α n * gap f' n m + unitScale f f' n) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨B, hB, hE⟩ := near_error hA hC
  refine ⟨fun κ hκ => hR.mono ?_, fun θ hθ => hR.mono ?_⟩
  · filter_upwards [menu_error hA hC (by positivity : 0 < κ * α₀), hα] with n h1 h2 X hX m hm
    have h0 : 0 ≤ smoothRisk f' n m := by unfold smoothRisk; positivity
    refine ((hX m hm).trans (h1 m hm)).trans ?_
    rw [mul_assoc]; gcongr
  · filter_upwards [hE, hα, near_menu hA, small_scale hf B hθ, eventually_ge_atTop 1]
      with n h1 h2 h3 h4 h5 X hX m hm
    have h0 := gap_nonneg hA h5 (Nat.cast_pos.mpr (hm.pos hA h5) : (0:ℝ) < m)
    have h6 : 0 ≤ θ * (α n * gap f' n m) := by have := hα₀.trans_le h2; positivity
    have := (hX m (h3 m hm)).trans ((h1 m hm).trans h4)
    linarith

/-- A bounded slope is $n^{o(1)}$. -/
theorem slow_of_le {α₁ : ℝ} (h : ∀ᶠ n : ℕ in atTop, α n ≤ α₁) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, α n ≤ (n:ℝ) ^ ε := fun ε hε => by
  filter_upwards [h, (tendsto_natCast_rpow hε).eventually_ge_atTop α₁] with n h1 h2
  exact h1.trans h2

/-- **The same theorem with the mean loss itself**, for slopes between two positive constants:
score = c + α (mean loss) + Z + R. -/
theorem share_law_mean (hf : UnitDensity f f') (hl : ∀ l, K < l → a l = 0)
    (hσ : 0 < formSize f f' K a v) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀)
    (hα : ∀ᶠ n : ℕ in atTop, α₀ ≤ α n ∧ α n ≤ α₁)
    (hs : Likely f fun n X => ∀ m ∈ menu n,
      score m X = c X + α n * riskAt f n m + form K a v f m X + R m X)
    (h1 : ∀ κ > (0:ℝ), Likely f fun n X => ∀ m ∈ menu n, |R m X| ≤ κ * (α n * smoothRisk f' n m))
    (h2 : ∀ θ > (0:ℝ), Likely f fun n X => ∀ m, CloseTo f' n m →
      |R m X| ≤ θ * (α n * gap f' n m + unitScale f f' n)) :
    HasShare f f' (@score) (noiseShare f f' K a v) := by
  obtain ⟨C, hC, hM⟩ := hf.risk_expansion
  have hα₁ : 0 < max α₁ 1 := by positivity
  let E : Score := fun {n} m _ => α n * (riskAt f n m - smoothRisk f' n m)
  have hE : Likely f fun n X => ∀ m ∈ menu n, |E (n := n) m X| ≤ errorSize (max α₁ 1 * C) n m := by
    refine (likely_inside hf.toUnitH1).mono ?_
    filter_upwards [hα, menu_pos, eventually_ge_atTop 1] with n h3 h4 h5 X _ m hm
    have h0 : 0 ≤ α n := hα₀.le.trans h3.1
    have h6 := hM n m h5 (h4 m hm)
    have h7 : α n ≤ max α₁ 1 := h3.2.trans (le_max_left _ _)
    have h8 : (0:ℝ) ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
    rw [errorSize, abs_mul, abs_of_nonneg h0, mul_assoc]
    refine le_trans (mul_le_mul h7 h6 (abs_nonneg _) hα₁.le) (le_add_of_nonneg_right h8)
  obtain ⟨e1, e2⟩ := small_rest hf.toUnitH1 (by positivity) hα₀ (hα.mono fun _ h => h.1) hE
  refine share_law hf (c := @c) (α := α) (R := fun {n} m X => R m X + E (n := n) m X)
    ⟨hl, hσ, ⟨α₀, hα₀, hα.mono fun _ h => h.1⟩, slow_of_le (hα.mono fun _ h => h.2), ?_,
      fun κ hκ => ?_, fun θ hθ => ?_⟩
  · refine hs.mono (.of_forall fun n X hX m hm => ?_)
    rw [hX m hm]; simp only [E]; ring
  · refine ((h1 _ (half_pos hκ)).and (e1 _ (half_pos hκ))).mono (.of_forall fun n X hX m hm => ?_)
    refine (abs_add_le _ _).trans ?_
    linarith [hX.1 m hm, hX.2 m hm]
  · refine ((h2 _ (half_pos hθ)).and (e2 _ (half_pos hθ))).mono (.of_forall fun n X hX m hm => ?_)
    refine (abs_add_le _ _).trans ?_
    linarith [hX.1 m hm, hX.2 m hm]

/-- A positive factor, and a term free of m, do not change the rule. -/
theorem HasShare.rescale (h : HasShare f f' (@score) ρ) {w : ℕ → ℝ}
    {c : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} (hw : ∀ᶠ n : ℕ in atTop, 0 < w n ∧
      ∀ m (X : Fin n → ℝ), score m X = w n * score' m X + c X) : HasShare f f' (@score') ρ := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hw] with n hn
  simp only [hn.2, add_le_add_iff_right, mul_le_mul_iff_right₀ hn.1]

/-- A rule that picks the same m with probability tending to one has the same share. -/
theorem HasShare.transfer (h : HasShare f f' (@score) ρ)
    (hs : Likely f fun n X => ∀ m ∈ menu n, (∀ k ∈ menu n, score' m X ≤ score' k X) →
      ∀ k ∈ menu n, score m X ≤ score k X) : HasShare f f' (@score') ρ := by
  intro ε hε
  have h1 : Likely f fun n X => ¬ ∃ m ∈ menu n, (∀ k ∈ menu n, score m X ≤ score k X) ∧
      ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - ρ| := by
    simpa only [Likely, not_not] using h ε hε
  suffices H : Likely f fun n X => ¬ ∃ m ∈ menu n, (∀ k ∈ menu n, score' m X ≤ score' k X) ∧
      ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - ρ| by
    simpa only [Likely, not_not] using H
  refine (h1.and hs).mono (.of_forall fun n X hX => ?_)
  rintro ⟨m, hm, hmin, hbad⟩
  exact hX.1 ⟨m, hm, hX.2 m hm hmin, hbad⟩

/-! ## The rules -/

/-- **Hindsight** has share 1: its score is the loss. -/
theorem hindsight_share (hf : UnitDensity f f') : HasShare f f' (fun {_} m X => lossAt f m X) 1 := by
  have e : formSize f f' 0 lossWeights 0 = 1 := by simp [formSize, lossWeights]
  have h := share_law_mean (score := fun {_} m X => lossAt f m X) (c := fun _ => 0)
    (α := fun _ => 1) (R := fun _ _ => 0) (v := 0) hf lossWeights_zero (by rw [e]; exact one_pos)
    one_pos (.of_forall fun _ => ⟨le_rfl, le_rfl⟩) ?_ ?_ ?_
  · rwa [show noiseShare f f' 0 lossWeights 0 = 1 by simp [noiseShare, e, lossWeights]] at h
  · refine (likely_inside hf.toUnitH1).mono ?_
    filter_upwards [menu_pos, eventually_ge_atTop 1] with n h1 h2 X hX m hm
    rw [lossAt_split hf.toUnitH1 (h1 m hm) h2 hX, form]; ring
  · refine fun κ hκ => (likely_inside hf.toUnitH1).mono (.of_forall fun n X _ m _ => ?_)
    have : 0 ≤ smoothRisk f' n m := by
      have := hf.nonuniform
      unfold smoothRisk slopeEnergy; positivity
    rw [abs_zero]; positivity
  · intro θ hθ
    refine (likely_inside hf.toUnitH1).mono ?_
    filter_upwards [unitScale_pos hf.toUnitH1, eventually_ge_atTop 1] with n h1 h2 X _ m hm
    have := gap_nonneg hf.nonuniform h2 (Nat.cast_pos.mpr (hm.pos hf.nonuniform h2) : (0:ℝ) < m)
    rw [abs_zero]; positivity

/-- **Lag rules**, also with a deterministic correction of order 1/n. -/
theorem lag_share (hf : UnitDensity f f') {β : ℝ} (hr : LagRule K a β) {p : ℕ → ℕ → ℝ} {P : ℝ}
    (hP : 0 ≤ P) (hp : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, |p n m| ≤ P / n) :
    HasShare f f' (fun {n} m X => lagCrit K a β m X + p n m) (lagShare f f' K a) := by
  obtain ⟨C, hC, hM⟩ := critMean_expansion hf hr
  let R : Score := fun {n} m X =>
    critMean f K a β n m - (a 0 + β) * smoothRisk f' n m + crossPart K a f m X + p n m
  have hx : Likely f fun n X => ∀ m ∈ menu n, |crossPart K a f m X| ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by
    refine Likely.mono (P := fun n X => ¬ ∃ m ∈ menu n,
      (n:ℝ) ^ (-(7 / 8) : ℝ) < |crossPart K a f m X|)
      (by simpa only [Likely, not_not] using cross_small hf K a) (.of_forall fun n X hX m hm => ?_)
    by_contra hcon
    exact hX ⟨m, hm, not_le.mp hcon⟩
  have big : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, K < m := by
    filter_upwards [menu_ge (by norm_num : (0:ℝ) < 1 / 3) (K + 1)] with n h m hm
    have := h m hm
    rw [rpow_zero, mul_one] at this
    exact_mod_cast (by linarith : (K:ℝ) < m)
  have hR : Likely f fun n X => ∀ m ∈ menu n, |R m X| ≤ errorSize (C + P) n m := by
    refine hx.mono ?_
    filter_upwards [hp, big, eventually_ge_atTop 1] with n h1 h2 h3 X hX m hm
    have h4 := hM n m h3 (h2 m hm)
    have h5 : 0 ≤ P * (1 / ((m:ℝ) ^ 2 * √m)) := by positivity
    have h6 := h1 m hm
    rw [div_eq_mul_one_div P] at h6
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h4 (hX m hm))) h6).trans ?_)
    rw [errorSize]; linarith
  obtain ⟨r1, r2⟩ := small_rest (α := fun _ => a 0 + β) hf.toUnitH1
    (add_pos_of_pos_of_nonneg hC hP) hr.pos (.of_forall fun _ => le_rfl) hR
  rw [show lagShare f f' K a = noiseShare f f' K a (2 * lagTotal K a) from lagShare_eq f f' K a]
  refine share_law hf (c := fun X => critFree f K a X) (α := fun _ => a 0 + β) (R := R)
    ⟨hr.lags, hr.formSize_pos hf.toUnitH1 _, ⟨_, hr.pos, .of_forall fun _ => le_rfl⟩,
      slow_of_le (.of_forall fun _ => le_rfl), (likely_inside hf.toUnitH1).mono ?_, r1, r2⟩
  filter_upwards [big, eventually_ge_atTop 1] with n h1 h2 X hX m hm
  rw [lagCrit_split hf.toUnitH1 K a β (by have := h1 m hm; omega) h2 hX]
  simp only [R]; ring

/-- Lag rules, as in `ranking_unit`. -/
theorem lag_share' (hf : UnitDensity f f') {β : ℝ} (hr : LagRule K a β) :
    HasShare f f' (fun {_} m X => lagCrit K a β m X) (lagShare f f' K a) := by
  simpa only [add_zero] using lag_share hf hr (p := fun _ _ => 0) (P := 0) le_rfl
    (.of_forall fun n m _ => by simp)

/-- **The best weights** with at most K lags. -/
theorem best_share (hf : UnitDensity f f') (hK : 0 < K) :
    HasShare f f' (fun {_} m X => lagCrit K (bestWeights K)
      (-12 * ∑ l ∈ Finset.Icc 1 K, (l:ℝ) ^ 2 * bestWeights K l - bestWeights K 0) m X)
      (√(1 - 3 / ((K + 1) * (2 * K + 1) * (2 * K + 3)))) :=
  bestWeights_share f f' hK ▸ lag_share' hf (bestWeights_rule hK)

/-- **Biased cross-validation.** -/
theorem biased_cv_share (hf : UnitDensity f f') :
    HasShare f f' (fun {_} m X => lagCrit 1 bcvWeights 10 m X) (3 / √10) :=
  bcv_share f f' ▸ lag_share' hf bcv_rule

/-- **Leave-one-out cross-validation**, in probability over the menu. -/
theorem cv_share (hf : UnitDensity f f') :
    HasShare f f' (@AIC.lscv) (-1 / √(1 + 3 * slopeRatio f f')) := by
  have h := lag_share hf AIC.rule (p := fun n m => -(2 * (m:ℝ) / (n + 1)) / n) (P := 2)
    (by norm_num) (by
      filter_upwards [menu_le] with n hn m hm
      have h : (m:ℝ) ≤ n := by exact_mod_cast hn m hm
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (m:ℝ) / (n + 1)), Nat.abs_cast]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < n + 1)).mpr
        (by linarith)) (by positivity))
  rw [AIC.coefficient] at h
  refine h.rescale (w := fun n => ((n:ℝ) - 1) / (n + 1)) (c := fun _ => 0) ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have hn' : (n:ℝ) ≠ 0 := by linarith
  have hd : (n:ℝ) - 1 ≠ 0 := by linarith
  refine ⟨div_pos (by linarith) (by positivity), fun m X => ?_⟩
  rw [AIC.leading, AIC.lscv, AIC.penalty]
  field_simp
  ring

/-- **The spline rule** has share 1, since it almost always picks the m of hindsight. -/
theorem spline_share (hf : UnitDensity f f') {s : ℝ} (hs : 0 < s) :
    HasShare f f' (fun {n} m X => splineCrit ⌈s * (n:ℝ) ^ (1 / 4 : ℝ)⌉₊ m X) 1 := by
  obtain ⟨p, hp, h⟩ := exact_choice_unit_rate hf hs
  have hl : Likely f fun n X => Recovers f X
      (fun m => splineCrit ⌈s * (n:ℝ) ^ (1 / 4 : ℝ)⌉₊ m X) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun _ => zero_le) h
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop)
  refine (hindsight_share hf).transfer ((hl.and hl).mono ?_)
  filter_upwards [menu_pos] with n h0 X hX m hm hmin k hk
  obtain ⟨⟨j, hj, hj0, h1, h2⟩, -⟩ := hX
  have hmj : m = j := by
    by_contra hne
    exact absurd (hmin j hj) (not_le.mpr (h1 m hm hne))
  subst hmj
  rcases eq_or_ne k m with rfl | hne
  · exact le_rfl
  · exact (h2 k (h0 k hk) hne).le

/-! ## In units of the gain of hindsight -/

/-- The gain of the rule over the gain of hindsight tends to the share, in probability. -/
theorem HasShare.over_gain (hf : UnitDensity f f') (h : HasShare f f' (@score) ρ) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
      (∀ k ∈ menu n, score m X ≤ score k X) ∧
      ε < |(unitRisk f n - lossAt f m X) / unitGain f n - ρ|}) atTop (𝓝 0) := by
  set δ := min 1 (ε / (4 + 2 * |ρ|))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (4 + 2 * |ρ|) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hg := (Metric.tendsto_nhds.mp (hindsight_unit f f' hf).2) (δ / 2) (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h δ hδ)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hg, unitScale_pos hf.toUnitH1] with n h1 h2
  refine measure_mono ?_
  rintro X ⟨m, hm, hmin, hbad⟩
  refine ⟨m, hm, hmin, ?_⟩
  by_contra! hcon
  refine absurd hbad (not_lt.mpr ?_)
  set g := unitGain f n / unitScale f f' n
  set x := (unitRisk f n - lossAt f m X) / unitScale f f' n
  rw [Real.dist_eq] at h1
  obtain ⟨g1, g2⟩ := abs_lt.mp h1
  have hg0 : 1 / 2 < g := by linarith
  have e : (unitRisk f n - lossAt f m X) / unitGain f n - ρ = ((x - ρ) - ρ * (g - 1)) / g := by
    have h3 : unitGain f n = g * unitScale f f' n := by simp only [g]; field_simp
    rw [h3]; simp only [x]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by linarith : 0 < g), div_le_iff₀ (by linarith)]
  have h4 : |ρ * (g - 1)| ≤ |ρ| * (δ / 2) := by rw [abs_mul]; gcongr
  have h5 := abs_sub (x - ρ) (ρ * (g - 1))
  nlinarith [abs_nonneg ρ]

end OracleCount.RegularSecond
