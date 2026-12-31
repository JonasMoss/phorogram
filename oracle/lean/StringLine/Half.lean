module

public import StringLine.HalfLimit
public import StringLine.Risk

/-! # The risk of the taut string on the half line

The string starts at 0 with the value 0 and ends at the greatest observation with the value 1.
`string_half`: for a density in H¹[0,∞) with finitely many monotone pieces and for the radii of
`string_line`, n^{2/3} E ∫_0^∞ (T-f)² → G ∫_0^∞ (f|f'|)^{2/3}. The value f(0) may be positive.
`string_exponential` is the example e^{-x}. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts HalfRisk

variable {f : ℝ → ℝ} {ε : ℕ → ℝ}

theorem half_sample (f : ℝ → ℝ) (n : ℕ) : lineSample (half f) n = OracleCount.sampleLaw n (halfLaw f) := by
  rw [lineSample, half_law]

/-- The observations are not negative. -/
theorem half_sample_nonneg (h : HalfH1 f) (n : ℕ) : ∀ᵐ X ∂lineSample (half f) n, ∀ i, 0 ≤ X i := by
  have hd := (half_right h).density
  have : IsProbabilityMeasure (tailLaw (half f)) := by
    refine ⟨?_⟩
    rw [tailLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hd.integrable (ae_of_all _ hd.nonneg), hd.total,
      ENNReal.ofReal_one]
  have h1 : ∀ᵐ x ∂tailLaw (half f), 0 ≤ x := by
    rw [half_law]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)
  exact ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually h1

theorem stepFn_left {l u : ℝ} {B : Bins} (h : BinsOf l u B) (v : ℝ × ℝ → ℝ) {x : ℝ} (hx : x < l) :
    stepFn B v x = 0 :=
  Finset.sum_eq_zero fun e he => indicator_of_notMem
    (fun h1 : x ∈ Ico e.1 e.2 => (((h.proper e he).1.trans h1.1).trans_lt hx).false) _

/-- **The risk of the taut string on the half line.** The string runs from (0,0) to (u,1), where u is
at least the greatest observation. T is its slope or its histogram. -/
theorem string_half_risk (h : HalfH1 f) (hp : HalfPieces f) (hε : Radius ε)
    {u : (n : ℕ) → (Fin n → ℝ) → ℝ} (hu : ∀ n, Measurable (u n)) (hw : ∀ n X i, X i ≤ u n X)
    {B : (n : ℕ) → (Fin n → ℝ) → Bins} {v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂OracleCount.sampleLaw n (halfLaw f),
      IsStringOn X (ε n) 0 (u n X) (B n X) (v n X))
    {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hT : (T = fun n X => stepFn (B n X) (v n X)) ∨
      T = fun n X => tautHist X (B n X) (v n X)) :
    (∀ᶠ n in atTop, (∀ᵐ X ∂OracleCount.sampleLaw n (halfLaw f),
        IntegrableOn (fun x => (T n X x - f x)^2) (Ici 0)) ∧
      Integrable (fun X => ∫ x in Ici 0, (T n X x - f x)^2) (OracleCount.sampleLaw n (halfLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (∫ x in Ici 0, (T n X x - f x)^2) ∂OracleCount.sampleLaw n (halfLaw f)) atTop
      (𝓝 (tautG * ∫ x in Ici 0, (f x * |deriv f x|)^(2/3:ℝ))) := by
  simp only [← half_sample] at hB ⊢
  have hR := half_right h
  have hd := hR.density
  obtain ⟨h1, h2⟩ := risk_of_limit hd hR.meas hε (l := fun _ _ => 0) (fun _ => measurable_const) hu
    (.of_forall fun n => (half_sample_nonneg h n).mono fun X hX i => ⟨hX i, hw n X i⟩)
    (J := tautG * ∫ x in Ioi 0, rough (half f) x)
    (mul_nonneg tautG_pos.le (integral_nonneg fun x => rough_nonneg hd x))
    (fun _ _ h1 => half_limit h hp hε (h1.mono fun _ h => ⟨h.1, h.2.mono fun _ h => ⟨_, h⟩⟩)) hB hT
  have e : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample (half f) n,
      (∫ x, (T n X x - half f x)^2) = ∫ x in Ici 0, (T n X x - f x)^2 := hB.mono fun n h3 =>
    h3.mono fun X h3 => by
      have h0 (x : ℝ) (hx : x < 0) : T n X x = 0 := by
        rcases hT with rfl | rfl
        · exact stepFn_left h3.part _ hx
        · exact stepFn_left h3.part _ hx
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) fun x hx => by
        have hx' : x < 0 := not_le.mp hx
        rw [h0 x hx', half_neg hx', sub_zero, zero_pow two_ne_zero]]
      exact setIntegral_congr_fun measurableSet_Ici fun x hx => by rw [half_eq hx]
  constructor
  · filter_upwards [h1, e] with n h3 h4
    refine ⟨h3.1.mono fun X h5 => ?_, h3.2.congr h4⟩
    exact h5.integrableOn.congr_fun (fun x hx => by beta_reduce; rw [half_eq hx]) measurableSet_Ici
  · rw [← half_rough]
    refine h2.congr' ?_
    filter_upwards [e] with n h3
    rw [integral_congr_ae h3]

/-- **Main theorem on the half line.** The string starts at (0,0) and ends at the greatest
observation with the value 1. For all n from some n₀ on it exists for almost every sample, and for
every choice of strings the scaled risk of the histogram tends to G ∫_0^∞ (f|f'|)^{2/3}. -/
theorem string_half (h : HalfH1 f) (hp : HalfPieces f) (hε : Radius ε) :
    (∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      ∀ᶠ n in atTop, ∀ᵐ X ∂OracleCount.sampleLaw n (halfLaw f),
        IsStringOn X (ε n) 0 (greatest X) (B n X) (v n X)) ∧
    ∀ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
      (∀ᶠ n in atTop, ∀ᵐ X ∂OracleCount.sampleLaw n (halfLaw f),
        IsStringOn X (ε n) 0 (greatest X) (B n X) (v n X)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x in Ici 0,
        (tautHist X (B n X) (v n X) x - f x)^2) ∂OracleCount.sampleLaw n (halfLaw f)) atTop
        (𝓝 (tautG * ∫ x in Ici 0, (f x * |deriv f x|)^(2/3:ℝ))) := by
  refine ⟨?_, fun B v hB => (string_half_risk h hp hε greatest_measurable
    (fun _ X i => (within_sample X i).2) hB (.inr rfl)).2⟩
  simp only [← half_sample]
  exact string_line_exists (half_right h).density hε (.of_forall fun n =>
    (half_sample_nonneg h n).mono fun X hX i => ⟨hX i, (within_sample X i).2⟩)

/-! ### The exponential density -/

theorem exp_half : HalfH1 fun x => Real.exp (-x) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x) ^ 2) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    simp only
    rw [← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  have hs : ContDiff ℝ 1 fun x : ℝ => Real.exp (-x) := by fun_prop
  have hd (x : ℝ) : deriv (fun x : ℝ => Real.exp (-x)) x = -Real.exp (-x) := by
    simpa using ((hasDerivAt_id x).neg.exp).deriv
  refine ⟨fun x _ => (Real.exp_pos _).le, fun b _ =>
    hs.contDiffOn.absolutelyContinuousOnInterval, ?_, hi, ?_⟩
  · rw [integral_Ici_eq_integral_Ioi]; exact integral_exp_neg_Ioi_zero
  · simpa only [hd, neg_sq] using hi

theorem exp_pieces : HalfPieces fun x => Real.exp (-x) :=
  ⟨0, fun _ => 0, monotone_const, rfl, fun _ _ _ _ hxy => Real.exp_le_exp.mpr (neg_le_neg hxy),
    fun i hi => (Nat.not_lt_zero i hi).elim⟩

/-- **The exponential density** e^{-x}, which has f(0) = 1. -/
theorem string_exponential (hε : Radius ε) {B : (n : ℕ) → (Fin n → ℝ) → Bins}
    {v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂OracleCount.sampleLaw n (halfLaw fun x => Real.exp (-x)),
      IsStringOn X (ε n) 0 (greatest X) (B n X) (v n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x in Ici 0, (tautHist X (B n X) (v n X) x -
      Real.exp (-x))^2) ∂OracleCount.sampleLaw n (halfLaw fun x => Real.exp (-x))) atTop
      (𝓝 (tautG * (3/4))) := by
  have e : ∫ x in Ici (0:ℝ), (Real.exp (-x) * |deriv (fun x : ℝ => Real.exp (-x)) x|)^(2/3:ℝ) = 3/4 := by
    have hd (x : ℝ) : deriv (fun x : ℝ => Real.exp (-x)) x = -Real.exp (-x) := by
      simpa using ((hasDerivAt_id x).neg.exp).deriv
    have h1 (x : ℝ) : (Real.exp (-x) * |deriv (fun x : ℝ => Real.exp (-x)) x|)^(2/3:ℝ) =
        Real.exp (-(4/3)*x) := by
      rw [hd, abs_neg, abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← Real.exp_mul]
      congr 1; ring
    simp only [h1]
    rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by norm_num), mul_zero, Real.exp_zero]
    norm_num
  exact e ▸ (string_half exp_half exp_pieces hε).2 B v hB

end OracleCount.StringLine
