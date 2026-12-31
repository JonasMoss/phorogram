import NumberPrice.Same

/-! # The loss of all equal bins at once -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ}

/-- The limiting loss of k equal bins with k w = z, in units of 1/(n w): noise z and bias. -/
def evenCurve (f : ℝ → ℝ) (c z : ℝ) : ℝ := z + c^3/12*(∫ x in (0:ℝ)..1, (deriv f x)^2)/z^2

theorem evenCurve_nonneg (f : ℝ → ℝ) {c z : ℝ} (hc : 0 < c) (hz : 0 < z) : 0 ≤ evenCurve f c z := by
  have : 0 ≤ ∫ x in (0:ℝ)..1, (deriv f x)^2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  unfold evenCurve
  exact add_nonneg hz.le (div_nonneg (mul_nonneg (div_nonneg (pow_nonneg hc.le 3) (by norm_num)) this) (sq_nonneg z))

theorem evenCurve_cont (f : ℝ → ℝ) (c : ℝ) {z : ℝ} (hz : 0 < z) : ContinuousAt (evenCurve f c) z := by
  unfold evenCurve
  exact continuousAt_id.add (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hz.ne'))

/-- Any k cuts have a loss of at least order 1/(k w)², in units of 1/(n w). -/
theorem cuts_low (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∃ a > 0, ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (e : Fin (k+1) → ℝ) (X : Fin n → ℝ), 0 < k → BinNumber.Cuts e →
      a ≤ (k*w n)^2*(n*w n*histLoss f X (cutBins e)) := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  refine ⟨a*(c^3/2), by positivity, ?_⟩
  filter_upwards [width_window hc hw₀ hw,
    (cube_limit hw).eventually (lt_mem_nhds (show c^3/2 < c^3 by linarith [show 0 < c^3 by positivity]))]
    with n hn hlow k e X hk he
  obtain ⟨n2, hpos, hle, hone, -⟩ := hn
  change c^3/2 < (n:ℝ)*w n^3 at hlow
  obtain ⟨R, Z, H⟩ := hctl n n2 (w n) hpos hle hone
  generalize w n = w at *
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  calc a*(c^3/2) ≤ a*(n*w^3) := by gcongr
    _ = (k*w)^2*(n*w*(a/(k:ℝ)^2)) := by field_simp
    _ ≤ _ := by have := H.low X k e he; gcongr

/-- **All equal bins at once**: noise plus bias, up to ε. -/
theorem even_values (h : FactorFour.Density f) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (sampleLaw f n).real {X | ∃ k : Numbers (w n), δ ≤ k*w n ∧
      ε < |n*w n*histLoss f X (cutBins (evenCuts k)) - evenCurve f c (k*w n)|} ≤ ε := by
  let I := ∫ x in (0:ℝ)..1, (deriv f x)^2
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  -- the bias
  let s := ε*δ^2/4/(c^3+1+I/12)
  have hs : 0 < s := by positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (even_bias_limit h.h1)) s hs
  have cube := Metric.tendsto_nhds.mp (cube_limit hw) (min s 1) (by positivity)
  filter_upwards [even_both h hc hw hδ hε (show 0 < ε/8 by positivity), cube,
    width_window hc (show (0:ℝ) < δ/(K+1) by positivity) hw] with n h1 h2 h3
  obtain ⟨n2, hpos, hle, hone, -⟩ := h3
  rw [le_div_iff₀ (by positivity)] at hle
  rw [Real.dist_eq] at h2
  change |(n:ℝ)*w n^3 - c^3| < _ at h2
  generalize w n = w at *
  have := sampleLaw_prob h.h1 n
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (measureReal_mono fun X hX => ?_).trans h1
  obtain ⟨k, hk, hX⟩ := hX
  refine ⟨k, hk, ?_⟩
  by_contra hno
  obtain ⟨x1, x2⟩ := not_or.mp hno
  refine absurd hX (not_lt.mpr ?_)
  have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
  have kK : K ≤ (k:ℕ) := by
    have h4 : w*((K:ℝ)+1) ≤ (k:ℕ)*w := hle.trans hk
    rw [mul_comm] at h4
    have := le_of_mul_le_mul_right h4 hpos
    exact_mod_cast (by linarith : (K:ℝ) ≤ (k:ℕ))
  have b := hK k kK
  rw [Real.dist_eq] at b
  have e1 := even_gap h.h1 k.2.1 X
  have e2 := loss_split h.h1 (evenCuts_cuts k.2.1) X
  simp only [evenCuts_len k.2.1] at e2
  rw [← Finset.sum_div] at e2
  set T := ∑ i : Fin k, massErr f X (evenCuts k i.castSucc) (evenCuts k i.succ)^2
  set A := ∑ i, avg f (evenCuts k) i * massErr f X (evenCuts k i.castSucc) (evenCuts k i.succ)
  set B := stepLoss f (evenCuts k) (avg f (evenCuts k))
  have e3 : T/(1/((k:ℕ):ℝ)) = (k:ℕ)*T := by field_simp
  rw [e3] at e2
  have b1 := scaled_abs (mul_pos hn' hpos) (not_le.mp x2).le
  have b2 := scaled_abs (mul_pos hn' hpos) (not_le.mp x1).le
  have e4 : n*w*(gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*(k:ℕ)/n) =
      2*(n*w*(A - center f X)) + 2*(n*w*((k:ℕ)*T)) - 2*((k:ℕ)*w) := by
    have : gapOf f X (cutBins (evenCuts k)) = 2*(A + (k:ℕ)*T) := by linarith
    have h7 : n*w*(2*(k:ℕ)/n) = 2*((k:ℕ)*w) := by field_simp
    rw [mul_sub, h7, this]; ring
  rw [e4] at b2
  -- the bias, scaled
  have b3 : |n*w^3*(((k:ℕ):ℝ)^2*B) - c^3*(I/12)| ≤ ε*δ^2/4 := by
    have e : n*w^3*(((k:ℕ):ℝ)^2*B) - c^3*(I/12) =
        n*w^3*(((k:ℕ):ℝ)^2*B - I/12) + (n*w^3 - c^3)*(I/12) := by ring
    have h5 := (h2.trans_le (min_le_left _ _)).le
    have h6 := (h2.trans_le (min_le_right _ _)).le
    have h7 : |n*w^3| ≤ c^3+1 := by
      rw [abs_of_pos (by positivity)]; linarith [(abs_le.mp h6).2]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (n*w^3), abs_mul (n*w^3 - c^3), abs_of_nonneg (show 0 ≤ I/12 by positivity)]
    calc _ ≤ (c^3+1)*s + s*(I/12) := by
          have := b.le
          gcongr
      _ = ε*δ^2/4 := by simp only [s]; field_simp
  have b4 : |n*w*B - c^3/12*I/((k:ℕ)*w)^2| ≤ ε/4 := by
    have e : n*w*B - c^3/12*I/((k:ℕ)*w)^2 =
        (n*w^3*(((k:ℕ):ℝ)^2*B) - c^3*(I/12))/((k:ℕ)*w)^2 := by field_simp
    rw [e, abs_div, abs_of_pos (show 0 < ((k:ℕ)*w)^2 by positivity), div_le_iff₀ (by positivity)]
    refine b3.trans ?_
    have : δ^2 ≤ ((k:ℕ)*w)^2 := pow_le_pow_left₀ hδ.le hk 2
    calc ε*δ^2/4 = ε/4*δ^2 := by ring
      _ ≤ _ := by gcongr
  rw [e2, mul_add]
  change |_ - ((k:ℕ)*w + c^3/12*I/((k:ℕ)*w)^2)| ≤ ε
  have b5 := abs_le.mp b4
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b5.1, b5.2]

end OracleCount.CountCurve
