module

public import StringLine.Limit
public import StringLine.Rule

/-! # The risk of the taut string on the line

`string_line_risk`: let f be a density in H¹(ℝ) with finitely many monotone pieces. Let the radius ε_n
satisfy n^{2/3} ε_n → ∞ and ε_n ≤ c n^{-1/2}. Let the string for ε_n be drawn on an interval that
contains the sample. For its slope and its histogram T, n^{2/3} E ∫ (T-f)² → G ∫ (f|f'|)^{2/3}.
There is no condition on the tails of f beyond monotonicity. `string_line_exists`: such strings
exist. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {f : ℝ → ℝ} {ε : ℕ → ℝ}

/-- The least and the greatest observation. -/
def least {n : ℕ} (X : Fin n → ℝ) : ℝ := ⨅ i, X i
def greatest {n : ℕ} (X : Fin n → ℝ) : ℝ := ⨆ i, X i

theorem least_measurable (n : ℕ) : Measurable (least (n := n)) :=
  Measurable.iInf fun i => measurable_pi_apply i
theorem greatest_measurable (n : ℕ) : Measurable (greatest (n := n)) :=
  Measurable.iSup fun i => measurable_pi_apply i

theorem within_sample {n : ℕ} (X : Fin n → ℝ) : Within X (least X) (greatest X) := fun i =>
  ⟨ciInf_le (Set.finite_range X).bddBelow i, le_ciSup (Set.finite_range X).bddAbove i⟩

theorem within_lt {n : ℕ} {X : Fin n → ℝ} {l u : ℝ} (hn : 2 ≤ n) (hX : Function.Injective X)
    (h : Within X l u) : l < u := by
  have h1 : X ⟨0, by omega⟩ ≠ X ⟨1, by omega⟩ := fun h => by simpa using hX h
  rcases lt_or_gt_of_ne h1 with h2 | h2
  · exact (h _).1.trans_lt (h2.trans_le (h _).2)
  · exact (h _).1.trans_lt (h2.trans_le (h _).2)

/-- **Strings exist** for almost every sample, on any interval that contains the sample. -/
theorem string_line_exists (hf : SquareDensity f) (hε : Radius ε)
    {l u : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hw : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, Within X (l n X) (u n X)) :
    ∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n,
        IsStringOn X (ε n) (l n X) (u n X) (B n X) (v n X) := by
  classical
  have h0 (n : ℕ) (X : Fin n → ℝ) : ∃ p : Bins × (ℝ × ℝ → ℝ),
      (∃ B v, IsStringOn X (ε n) (l n X) (u n X) B v) → IsStringOn X (ε n) (l n X) (u n X) p.1 p.2 := by
    by_cases h : ∃ B v, IsStringOn X (ε n) (l n X) (u n X) B v
    · obtain ⟨B, v, h⟩ := h; exact ⟨(B,v), fun _ => h⟩
    · exact ⟨(∅, 0), fun h1 => (h h1).elim⟩
  choose p hp using h0
  refine ⟨fun n X => (p n X).1, fun n X => (p n X).2, ?_⟩
  filter_upwards [hε.rates.big 1, eventually_ge_atTop 2, hw] with n h1 hn hw
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  filter_upwards [line_inj hf n, hw] with X hX hw
  obtain ⟨s, H, -, -, h2⟩ := exists_line_rule (n := n) (ε := ε n) (by omega)
    (by rw [div_le_iff₀ hn0]; linarith) (measurable_const (a := l n X)) (measurable_const (a := u n X))
  exact hp n X (h2 X hX (within_lt hn hX hw) hw).1

/-- From a limit for extended numbers and measurable rules to the statement about strings. -/
theorem risk_of_limit (hd : SquareDensity f) (hc : Measurable f) (hε : Radius ε)
    {l u : (n : ℕ) → (Fin n → ℝ) → ℝ} (hl : ∀ n, Measurable (l n)) (hu : ∀ n, Measurable (u n))
    (hw : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, Within X (l n X) (u n X)) {J : ℝ} (hJ : 0 ≤ J)
    (hlimit : ∀ (k : Bool) (T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ), (∀ᶠ n in atTop,
      Measurable (fun p : (Fin n → ℝ) × ℝ => T n p.1 p.2) ∧ ∀ᵐ X ∂lineSample f n,
        Within X (l n X) (u n X) ∧ Kind X (ε n) k (l n X) (u n X) (T n X)) →
      Tendsto (fun n => scale n * ∫⁻ X, lineErr f (T n X) univ ∂lineSample f n) atTop
        (𝓝 (ENNReal.ofReal J)))
    {B : (n : ℕ) → (Fin n → ℝ) → Bins} {v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, IsStringOn X (ε n) (l n X) (u n X) (B n X) (v n X))
    {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hT : (T = fun n X => stepFn (B n X) (v n X)) ∨
      T = fun n X => tautHist X (B n X) (v n X)) :
    (∀ᶠ n in atTop, (∀ᵐ X ∂lineSample f n, Integrable fun x => (T n X x - f x)^2) ∧
      Integrable (fun X => ∫ x, (T n X x - f x)^2) (lineSample f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (T n X x - f x)^2) ∂lineSample f n) atTop
      (𝓝 J) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Bool, T = fun n X => cond k (tautHist X (B n X) (v n X)) (stepFn (B n X) (v n X)) := by
    rcases hT with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  -- a measurable version
  have h0 (n : ℕ) : ∃ T₀ : (Fin n → ℝ) → ℝ → ℝ, (2 ≤ n ∧ 1/(n:ℝ) ≤ ε n) →
      Measurable (fun p : (Fin n → ℝ) × ℝ => T₀ p.1 p.2) ∧
      ∀ X, Function.Injective X → Within X (l n X) (u n X) → ∀ B v, IsStringOn X (ε n) (l n X) (u n X) B v →
        cond k (tautHist X B v) (stepFn B v) = T₀ X := by
    by_cases h : 2 ≤ n ∧ 1/(n:ℝ) ≤ ε n
    swap
    · exact ⟨0, fun h1 => (h h1).elim⟩
    obtain ⟨s, H, h1, h2, h3⟩ := exists_line_rule (by omega) h.2 (hl n) (hu n)
    refine ⟨cond k H s, fun _ => ⟨by cases k <;> assumption, fun X hX hw B v hB => ?_⟩⟩
    obtain ⟨h4, h5⟩ := (h3 X hX (within_lt h.1 hX hw) hw).2 B v hB
    cases k
    · exact h4
    · exact h5
  choose T₀ hT₀ using h0
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1/(n:ℝ) ≤ ε n := by
    filter_upwards [hε.rates.big 1, eventually_ge_atTop 2] with n h1 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact ⟨hn, by rw [div_le_iff₀ hn0]; linarith⟩
  have hsame : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, T n X = T₀ n X := by
    filter_upwards [hlarge, hB, hw] with n h1 h2 h5
    filter_upwards [h2, line_inj hd n, h5] with X h3 h4 h5
    rw [hk]; exact (hT₀ n h1).2 X h4 h5 _ _ h3
  have hkind : ∀ᶠ n in atTop, Measurable (fun p : (Fin n → ℝ) × ℝ => T₀ n p.1 p.2) ∧
      ∀ᵐ X ∂lineSample f n, Within X (l n X) (u n X) ∧
        Kind X (ε n) k (l n X) (u n X) (T₀ n X) := by
    filter_upwards [hlarge, hB, hsame, hw] with n h1 h2 h3 hw
    refine ⟨(hT₀ n h1).1, ?_⟩
    filter_upwards [h2, h3, line_inj hd n, hw] with X h4 h5 h6 hw
    obtain ⟨m, t, w, hD⟩ := h4.drawn (within_lt h1.1 h6 hw) hw h6 (by omega) h1.2
    exact ⟨hw, _, _, _, m, t, w, hD, by rw [← h5, hk]⟩
  have hlim := hlimit k T₀ hkind
  have hfin : ∀ᶠ n in atTop, ∫⁻ X, lineErr f (T₀ n X) univ ∂lineSample f n ≠ ⊤ := by
    filter_upwards [hlim.eventually_lt_const ENNReal.ofReal_lt_top, cube_top.eventually_gt_atTop 0]
      with n h1 h2 h3
    rw [h3, scale, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h1
    exact h1.false
  -- the loss as a real number
  have hreal : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, Integrable (fun x => (T n X x - f x)^2) ∧
      ∫ x, (T n X x - f x)^2 = (lineErr f (T₀ n X) univ).toReal := by
    filter_upwards [hkind, hsame, hfin] with n h1 h2 h3
    filter_upwards [h2, ae_lt_top (lineErr_measurable hc h1.1 univ) h3] with X h4 h5
    have hm : Measurable fun x => (T n X x - f x)^2 := by
      rw [h4]
      exact ((h1.1.comp (measurable_const.prodMk measurable_id)).sub hc).pow_const 2
    rw [lineErr, setLIntegral_univ, ← h4] at h5
    rw [lineErr, setLIntegral_univ, ← h4]
    refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => sq_nonneg _) hm.aestronglyMeasurable⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact h5
  have hint : ∀ᶠ n in atTop, Integrable (fun X => (lineErr f (T₀ n X) univ).toReal) (lineSample f n) := by
    filter_upwards [hkind, hfin] with n h1 h2
    exact integrable_toReal_of_lintegral_ne_top (lineErr_measurable hc h1.1 univ).aemeasurable h2
  constructor
  · filter_upwards [hreal, hint] with n h1 h2
    exact ⟨h1.mono fun X h => h.1, h2.congr (h1.mono fun X h => h.2.symm)⟩
  · have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim
    rw [ENNReal.toReal_ofReal hJ] at h1
    refine h1.congr' ?_
    filter_upwards [hreal, hkind, hfin] with n h2 h3 h4
    have hm := lineErr_measurable hc h3.1 univ
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_mul, scale, ENNReal.toReal_ofReal (sq_nonneg _), cube_sq,
      integral_congr_ae (h2.mono fun X h => h.2), integral_toReal hm.aemeasurable (ae_lt_top hm h4)]

/-- **The risk of the taut string on the line.** -/
theorem string_line_risk (hf : LineH1 f) (hp : Pieces f) (hε : Radius ε)
    {l u : (n : ℕ) → (Fin n → ℝ) → ℝ} (hl : ∀ n, Measurable (l n)) (hu : ∀ n, Measurable (u n))
    (hw : ∀ n X, Within X (l n X) (u n X))
    {B : (n : ℕ) → (Fin n → ℝ) → Bins} {v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, IsStringOn X (ε n) (l n X) (u n X) (B n X) (v n X))
    {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hT : (T = fun n X => stepFn (B n X) (v n X)) ∨
      T = fun n X => tautHist X (B n X) (v n X)) :
    (∀ᶠ n in atTop, (∀ᵐ X ∂lineSample f n, Integrable fun x => (T n X x - f x)^2) ∧
      Integrable (fun X => ∫ x, (T n X x - f x)^2) (lineSample f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (T n X x - f x)^2) ∂lineSample f n) atTop
      (𝓝 (tautG * ∫ x, (f x * |deriv f x|)^(2/3:ℝ))) :=
  risk_of_limit hf.density (LineRisk.lineH1_cont hf).measurable hε hl hu
    (.of_forall fun n => ae_of_all _ (hw n))
    (mul_nonneg tautG_pos.le (integral_nonneg fun x => rough_nonneg hf.density x))
    (fun _ _ h => line_limit hf hp hε (h.mono fun _ h => ⟨h.1, h.2.mono fun _ h => ⟨_, _, h⟩⟩)) hB hT

/-- **Main theorem.** The string between the least and the greatest observation. For all n from
some n₀ on it exists for almost every sample, and for every choice of strings the scaled risk of
the histogram tends to G ∫ (f|f'|)^{2/3}. -/
theorem string_line (hf : LineH1 f) (hp : Pieces f) (hε : Radius ε) :
    (∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n,
        IsStringOn X (ε n) (least X) (greatest X) (B n X) (v n X)) ∧
    ∀ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      (∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n,
        IsStringOn X (ε n) (least X) (greatest X) (B n X) (v n X)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (∫ x, (tautHist X (B n X) (v n X) x - f x)^2) ∂lineSample f n) atTop
        (𝓝 (tautG * ∫ x, (f x * |deriv f x|)^(2/3:ℝ))) :=
  ⟨string_line_exists hf.density hε (.of_forall fun _ => ae_of_all _ within_sample), fun _ _ hB =>
    (string_line_risk hf hp hε least_measurable greatest_measurable (fun _ X => within_sample X) hB
      (.inr rfl)).2⟩

end OracleCount.StringLine
