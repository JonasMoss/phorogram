import NumberPrice.Rate
import CountCurve.Regret
import CountCurve.Exists

/-! # The best fit at a price

The number of bins minimises score plus p k/n over all k, and among the fits with k bins the near-best one
is used. Then k w is close to the slope of the curve at p, and the loss is the one at that number. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ} {n : ℕ} {w p : ℝ}

/-- The number of bins K has the least score plus p/n per bin. AIC has p = 2. -/
structure PricedChoice (p : ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : (Fin n → ℝ) → Numbers w) : Prop where
  meas : ∀ k, MeasurableSet {X | K X = k}
  best : ∀ X k, score X (cutBins (c (K X) X)) + p*(K X)/n ≤ score X (cutBins (c k X)) + p*k/n

theorem exists_priced (n : ℕ) {w τ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hτ : 0 < τ) (p : ℝ) :
    ∃ (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : (Fin n → ℝ) → Numbers w),
      Fits w τ c ∧ PricedChoice p c K := by
  choose c hc hb using fun k : Numbers w => exists_nearBest n hw k.2.1 k.2.2 hτ
  have hF : Fits w τ c := ⟨hc, hb⟩
  have : Nonempty (Numbers w) := ⟨⟨1, le_rfl, by simpa using hw1⟩⟩
  have := numbers_finite hw
  obtain ⟨K, h1, h2⟩ := exists_least (S := fun X (k : Numbers w) => score X (cutBins (c k X)) + p*k/n)
    fun k => (hF.score_meas hw k).add_const _
  exact ⟨c, K, hF, h1, h2⟩

/-- The choice in units of 1/(n w): loss minus centred gap plus price. -/
theorem PricedChoice.scaled {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {K : (Fin n → ℝ) → Numbers w} (hK : PricedChoice p c K) (hn : 0 < n) (hw : 0 < w) (X : Fin n → ℝ)
    (k : Numbers w) : n*w*listLoss f c (K X) X - cgap f c (K X) X + p*((K X)*w) ≤
      n*w*listLoss f c k X - cgap f c k X + p*(k*w) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (hK.best X k) (show 0 ≤ n*w by positivity)
  have e : ∀ l : Numbers w, n*w*listLoss f c l X - cgap f c l X + p*(l*w) =
      n*w*(score X (cutBins (c l X)) + p*l/n) + n*w*((∫ x in (0:ℝ)..1, f x^2) + 2*center f X) := fun l => by
    simp only [cgap, gapOf, listLoss]; field_simp; ring
  rw [e, e]; linarith

/-- The loss of the best fit at a price under the envelope of `bounds`, and few bins are rare. -/
theorem priced_bounds (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (p : ℝ) :
    ∃ A V : ℝ, 0 < A ∧ 0 < V ∧ (∀ ε > 0, ∃ δ > 0, δ ≤ ε ∧ ∀ᶠ n : ℕ in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d → 0 ≤ τ → n*w n*τ ≤ 1 →
      ∀ K, PricedChoice p d K → (sampleLaw f n).real {X | (K X)*w n < δ} ≤ ε) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ E B : (Fin n → ℝ) → ℝ, (∀ X, 1 ≤ E X) ∧
      Integrable (fun X => E X^2) (sampleLaw f n) ∧ ∫ X, E X^2 ∂sampleLaw f n ≤ V ∧
      Integrable B (sampleLaw f n) ∧ ∫ X, |B X| ∂sampleLaw f n ≤ ε ∧ ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d → 0 ≤ τ → n*w n*τ ≤ 1 →
      ∀ K, PricedChoice p d K → Integrable (fun X => listLoss f d (K X) X) (sampleLaw f n) ∧
        ∀ᵐ X ∂sampleLaw f n, n*w n*listLoss f d (K X) X ≤ A*E X + |B X| := by
  obtain ⟨A, a, V, hA, ha, hV, H⟩ := bounds h hne hc hw (δ := 1/2) (by norm_num)
  let A' := 7*A + 2*|p|
  have hA' : 0 < A' := by positivity
  have main : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ E B : (Fin n → ℝ) → ℝ, (∀ X, 1 ≤ E X) ∧
      Integrable (fun X => E X^2) (sampleLaw f n) ∧ ∫ X, E X^2 ∂sampleLaw f n ≤ V ∧
      Integrable B (sampleLaw f n) ∧ ∫ X, |B X| ∂sampleLaw f n ≤ ε ∧ ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d → 0 ≤ τ → n*w n*τ ≤ 1 →
      ∀ K, PricedChoice p d K → Integrable (fun X => listLoss f d (K X) X) (sampleLaw f n) ∧
        (∀ᵐ X ∂sampleLaw f n, n*w n*listLoss f d (K X) X ≤ A'*E X + |B X|) ∧
        ∀ k X, a ≤ (k*w n)^2*(n*w n*listLoss f d k X) := fun ε hε => by
    filter_upwards [H, err_small h hc hw (δ := 1/2) (by norm_num) (show 0 < ε/4 by positivity),
      width_window hc (show (0:ℝ) < 1/2 by norm_num) hw] with n h1 h2 h3
    obtain ⟨n2, hpos, hle, hone, -⟩ := h3
    obtain ⟨E, E1, iE, i2, vE, h1⟩ := h1
    generalize w n = w at *
    obtain ⟨j, j1, j2⟩ := number_near (z := 1) hpos (by linarith) le_rfl
    have j3 : 1/2 ≤ j*w := by linarith
    obtain ⟨b1, b2⟩ := h2 j j3
    refine ⟨E, fun X => 4*err f w j X, E1, i2, vE, b1.const_mul 4, ?_, fun τ d hd hτ0 hτ K hK => ?_⟩
    · simp_rw [abs_mul]
      rw [integral_const_mul]; norm_num; linarith
    obtain ⟨-, -, g1, g2⟩ := h1 τ d hd hτ0 hτ
    have hs0 : 0 < n*w := zero_lt_one.trans_le hone
    have pt : ∀ᵐ X ∂sampleLaw f n, n*w*listLoss f d (K X) X ≤ A'*E X + |4*err f w j X| := by
      filter_upwards [g2] with X hX
      have q1 := hK.scaled (f := f) (by omega) hpos X j
      have q2 := (hX.2 (K X) j j3).1
      have q3 := (hX.2 j j j3).2
      have q4 := hX.1 j j3
      have q5 : p*(j*w) - p*((K X)*w) ≤ |p| * E X := by
        rw [← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have : |(j:ℕ)*w - (K X:ℕ)*w| ≤ 1 := by
          have k0 : 0 ≤ ((K X:ℕ):ℝ)*w := by positivity
          have k1 := (K X).2.2
          rw [abs_le]; constructor <;> linarith
        exact mul_le_mul_of_nonneg_left (this.trans (E1 X)) (abs_nonneg p)
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 4 by norm_num)]
      simp only [A']; linarith
    refine ⟨?_, pt, g1⟩
    have hm := choice_meas hK.meas h.h1 hpos hd
    refine (((iE.const_mul A').add (b1.const_mul 4).abs).const_mul (n*w)⁻¹).mono' hm.aestronglyMeasurable ?_
    filter_upwards [pt] with X hX
    rw [Real.norm_of_nonneg (show 0 ≤ listLoss f d (K X) X from histLoss_nonneg _ _ _),
      inv_mul_eq_div, le_div_iff₀ hs0, mul_comm]
    exact hX
  refine ⟨A', V, hA', hV, fun ε hε => ?_, fun ε hε => ?_⟩
  · let δ := min ε √(ε*a/(A'*V+1))
    have hδ : 0 < δ := lt_min hε (by positivity)
    have hδ2 : δ^2*(A'*V+1) ≤ ε*a := by
      rw [← le_div_iff₀ (by positivity)]
      exact (pow_le_pow_left₀ hδ.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    refine ⟨δ, hδ, min_le_left _ _, ?_⟩
    filter_upwards [main 1 one_pos, width_window hc one_pos hw] with n h1 h3 τ d hd hτ0 hτ K hK
    obtain ⟨n2, hpos, -, hone, -⟩ := h3
    obtain ⟨E, B, E1, i2, vE, iB, vB, h1⟩ := h1
    obtain ⟨iL, pt, low⟩ := h1 τ d hd hτ0 hτ K hK
    generalize w n = w at *
    have := sampleLaw_prob h.h1 n
    have hs0 : 0 < n*w := zero_lt_one.trans_le hone
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw f n) (f := fun X => n*w*listLoss f d (K X) X)
      (ae_of_all _ fun X => mul_nonneg hs0.le (histLoss_nonneg _ _ _)) (iL.const_mul _) (a/δ^2)
    have up : ∫ X, n*w*listLoss f d (K X) X ∂sampleLaw f n ≤ A'*V + 1 := by
      have := integral_mono_ae (iL.const_mul (n*w)) ((i2.const_mul A').add iB.abs)
        (pt.mono fun X hX => hX.trans (by
          have : E X ≤ E X^2 := by nlinarith [E1 X]
          simp only [Pi.add_apply]; gcongr))
      simp only [Pi.add_apply] at this
      rw [integral_add (i2.const_mul A') iB.abs, integral_const_mul, integral_const_mul] at this
      have := mul_le_mul_of_nonneg_left vE hA'.le
      rw [integral_const_mul]; linarith
    have sub : (sampleLaw f n).real {X | (K X)*w < δ} ≤
        (sampleLaw f n).real {X | a/δ^2 ≤ n*w*listLoss f d (K X) X} := by
      refine measureReal_mono fun X hX => ?_
      have hX : ((K X:ℕ):ℝ)*w < δ := hX
      change a/δ^2 ≤ _
      rw [div_le_iff₀ (by positivity), mul_comm]
      refine (low (K X) X).trans ?_
      have : 0 ≤ n*w*listLoss f d (K X) X := mul_nonneg hs0.le (histLoss_nonneg _ _ _)
      gcongr
    refine sub.trans ?_
    have := mk.trans up
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    have : a*(sampleLaw f n).real {X | a/δ^2 ≤ n*w*listLoss f d (K X) X} ≤ a*ε := by linarith
    exact le_of_mul_le_mul_left this ha
  · filter_upwards [main ε hε] with n hn
    obtain ⟨E, B, h1, h2, h3, h4, h5, h6⟩ := hn
    exact ⟨E, B, h1, h2, h3, h4, h5, fun τ d hd hτ0 hτ K hK =>
      ⟨(h6 τ d hd hτ0 hτ K hK).1, (h6 τ d hd hτ0 hτ K hK).2.1⟩⟩

end OracleCount.CountCurve
