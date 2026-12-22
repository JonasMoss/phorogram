module

public import TailCounts.Family
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit densities with counts above n^{2/3} -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {p : ℝ}

/-- 1/(s (log s)^p), normalized, with s = √(e^{2e}+x²). -/
def powerDensity (p : ℝ) (x : ℝ) : ℝ :=
  1 / (smoothAbs x * Real.log (smoothAbs x) ^ p) /
    ∫ t, 1 / (smoothAbs t * Real.log (smoothAbs t) ^ p)

/-- 1/(s log s (log log s)²), normalized. -/
def logDensity (x : ℝ) : ℝ :=
  1 / (smoothAbs x * Real.log (smoothAbs x) * Real.log (Real.log (smoothAbs x)) ^ 2) /
    ∫ t, 1 / (smoothAbs t * Real.log (smoothAbs t) * Real.log (Real.log (smoothAbs t)) ^ 2)

theorem powerGen (hp : 1 < p) : TailGen (fun y => y ^ (-p)) (fun y => y ^ (1 - p) / (p - 1)) := by
  have he := Real.exp_pos 1
  have hp1 : p - 1 ≠ 0 := by linarith
  refine ⟨fun y hy => Real.rpow_pos_of_pos (he.trans_le hy) _, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => (Real.continuousAt_rpow_const _ _ (Or.inl (he.trans_le hy).ne')).continuousWithinAt
  · exact fun a ha b _ hab => Real.rpow_le_rpow_of_nonpos (he.trans_le ha) hab (by linarith)
  · intro y hy
    have := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (he.trans_le hy).ne')).div_const (p - 1)
    refine this.congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring]
    field_simp; ring
  · have := (tendsto_rpow_neg_atTop (show 0 < p - 1 by linarith)).div_const (p - 1)
    simpa using this

theorem powerDensity_eq (p : ℝ) : powerDensity p = tailDensity fun y => y ^ (-p) := by
  have h (x : ℝ) : 1 / (smoothAbs x * Real.log (smoothAbs x) ^ p) =
      rawTail (fun y => y ^ (-p)) x := by
    have : 0 ≤ Real.log (smoothAbs x) := (Real.exp_pos 1).le.trans (log_smoothAbs_ge x)
    change _ = Real.log (smoothAbs x) ^ (-p) / smoothAbs x
    rw [Real.rpow_neg this, one_div, mul_inv, div_eq_mul_inv, mul_comm]
  funext x
  unfold powerDensity tailDensity
  simp_rw [h]

theorem powerDensity_density (hp : 1 < p) : SquareDensity (powerDensity p) := by
  rw [powerDensity_eq]; exact (powerGen hp).density

/-- **Order n^{1/p}.** For p > 1 the density 1/(s (log s)^p) has m⁻ ≥ c n^{1/p} with
probability tending to one. This exceeds n^{2/3} exactly when p < 3/2. -/
theorem power_counts (hp : 1 < p) : ∃ c > 0, Tendsto (fun n : ℕ =>
    sampleLaw n (tailLaw (powerDensity p))
      {X | (leastCount (powerDensity p) X : ℝ) < c * (n : ℝ) ^ (1 / p)}) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hroot : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / p)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hC : 0 < 2 ^ (1 - p) / (p - 1) := div_pos (by positivity) (by linarith)
  have hval : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ((2 * (n : ℝ) ^ (1 / p)) ^ (1 - p) / (p - 1)) =
      2 ^ (1 - p) / (p - 1) * (n : ℝ) ^ (1 / p) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn'.le]
    have : (n : ℝ) ^ (1 / p) = n * (n : ℝ) ^ (1 / p * (1 - p)) := by
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn']
      congr 1; field_simp; ring
    rw [this]; ring
  obtain ⟨c, hc, h⟩ := (powerGen hp).counts hroot zero_le_one
    (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← Real.rpow_mul hn'.le, show 1 / p * -p = -1 by field_simp, Real.rpow_neg_one,
        mul_inv_cancel₀ hn'.ne'])
    ((hroot.const_mul_atTop hC).congr' (hval.mono fun _ h => h.symm))
  rw [powerDensity_eq]
  refine ⟨c * (2 ^ (1 - p) / (p - 1)), by positivity, h.congr' ?_⟩
  filter_upwards [hval] with n hn
  rw [hn, mul_assoc]

/-- Every exponent strictly between 2/3 and 1 occurs. -/
theorem exponents {θ : ℝ} (h₁ : 2 / 3 < θ) (h₂ : θ < 1) :
    ∃ p, 1 < p ∧ p < 3 / 2 ∧ SquareDensity (powerDensity p) ∧ ∃ c > 0, Tendsto (fun n : ℕ =>
      sampleLaw n (tailLaw (powerDensity p))
        {X | (leastCount (powerDensity p) X : ℝ) < c * (n : ℝ) ^ θ}) atTop (𝓝 0) := by
  have h0 : 0 < θ := by linarith
  have hp : 1 < 1 / θ := by rw [lt_div_iff₀ h0]; linarith
  refine ⟨1 / θ, hp, by rw [div_lt_iff₀ h0]; linarith, powerDensity_density hp, ?_⟩
  simpa using power_counts hp

theorem logGen : TailGen (fun y => 1 / (y * Real.log y ^ 2)) (fun y => 1 / Real.log y) := by
  have he := Real.exp_pos 1
  have hl {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ Real.log y :=
    (Real.le_log_iff_exp_le (he.trans_le hy)).mpr hy
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun a ha b hb hab => ?_, fun y hy => ?_, ?_⟩
  · have := hl hy
    have := he.trans_le hy
    positivity
  · have h1 := hl hy
    have h2 := he.trans_le hy
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log h2.ne').pow 2))
      (by positivity)
  · have h1 := hl ha
    have h2 := he.trans_le ha
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_mul hab (pow_le_pow_left₀ (by linarith) (Real.log_le_log h2 hab) 2)
      (by positivity) (h2.trans_le hab).le
  · have h1 := hl hy
    have h2 := he.trans_le hy
    have := (Real.hasDerivAt_log h2.ne').inv (by linarith : Real.log y ≠ 0)
    simp only [one_div]
    refine this.congr_deriv ?_
    field_simp
  · exact Real.tendsto_log_atTop.inv_tendsto_atTop.congr fun y => by simp

theorem logDensity_eq : logDensity = tailDensity fun y => 1 / (y * Real.log y ^ 2) := by
  have h (x : ℝ) :
      1 / (smoothAbs x * Real.log (smoothAbs x) * Real.log (Real.log (smoothAbs x)) ^ 2) =
      rawTail (fun y => 1 / (y * Real.log y ^ 2)) x := by
    unfold rawTail
    rw [div_div, mul_comm _ (smoothAbs x), mul_assoc]
  funext x
  unfold logDensity tailDensity
  simp_rw [h]

theorem logDensity_density : SquareDensity logDensity := by
  rw [logDensity_eq]; exact logGen.density

/-- **Order n/log n.** -/
theorem log_counts : ∃ c > 0, Tendsto (fun n : ℕ => sampleLaw n (tailLaw logDensity)
      {X | (leastCount logDensity X : ℝ) < c * (n / Real.log n)}) atTop (𝓝 0) := by
  have hlow : ∀ᶠ n : ℕ in atTop, 1 / 2 * ((n : ℝ) / Real.log n) ≤ n * (1 / Real.log (2 * n)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : 0 < Real.log n := Real.log_pos (by linarith)
    have h1 : Real.log (2 * n) ≤ 2 * Real.log n := by
      rw [Real.log_mul (by norm_num) (by linarith), two_mul]
      linarith [Real.log_le_log two_pos hn']
    have h2 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
    rw [show 1 / 2 * ((n : ℝ) / Real.log n) = n * (1 / (2 * Real.log n)) by field_simp]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h2 h1) (by linarith)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) / Real.log n) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    refine (h1.inv_tendsto_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp [inv_div]
  obtain ⟨c, hc, h⟩ := logGen.counts tendsto_natCast_atTop_atTop zero_le_one
    (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr
        (Real.exp_one_lt_three.le.trans hn')
      have h2 : 1 ≤ Real.log n ^ 2 := one_le_pow₀ h1
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith)
    (tendsto_atTop_mono' atTop hlow (hlim.const_mul_atTop (by norm_num)))
  rw [logDensity_eq]
  refine ⟨c / 2, by positivity, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [hlow] with n hn
  refine measure_mono fun X hX => ?_
  have hX' : (leastCount (tailDensity fun y => 1 / (y * Real.log y ^ 2)) X : ℝ) <
    c / 2 * (n / Real.log n) := hX
  refine lt_of_lt_of_le hX' ?_
  calc c / 2 * ((n : ℝ) / Real.log n) = c * (1 / 2 * (n / Real.log n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn hc.le

/-- Both forms of the lower bound for the counts of an iid sequence: in probability and in mean.
The mean is a lower integral. It equals the expectation whenever the count is measurable. -/
theorem iid_counts {f : ℝ → ℝ} (hf : SquareDensity f) {b : ℕ → ℝ}
    (h : Tendsto (fun n => sampleLaw n (tailLaw f) {X | (leastCount f X : ℝ) < b n}) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = tailLaw f) :
    Tendsto (fun n => P {ω | (leastCount f (fun i : Fin n => Y i ω) : ℝ) < b n}) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ENNReal.ofReal (b n / 2) ≤
        ∫⁻ ω, (leastCount f (fun i : Fin n => Y i ω) : ℝ≥0∞) ∂P := by
  have := hf.prob
  have h1 := seq_transfer hY hind hlaw h
  exact ⟨h1, mean_ge_of_prob (Ω := fun _ => Ω) (fun _ => P)
    (m := fun n ω => leastCount f (fun i : Fin n => Y i ω)) h1⟩

/-- **Order n^{1/p} for iid data.** -/
theorem power_counts_iid (hp : 1 < p) : ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}, (∀ i, Measurable (Y i)) →
    ProbabilityTheory.iIndepFun Y P → (∀ i, P.map (Y i) = tailLaw (powerDensity p)) →
    Tendsto (fun n : ℕ => P {ω | (leastCount (powerDensity p) (fun i : Fin n => Y i ω) : ℝ) <
        c * (n : ℝ) ^ (1 / p)}) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n : ℝ) ^ (1 / p) / 2) ≤
        ∫⁻ ω, (leastCount (powerDensity p) (fun i : Fin n => Y i ω) : ℝ≥0∞) ∂P := by
  obtain ⟨c, hc, h⟩ := power_counts hp
  exact ⟨c, hc, fun hY hi hl => iid_counts (powerDensity_density hp) h hY hi hl⟩

/-- **Order n/log n for iid data.** -/
theorem log_counts_iid : ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}, (∀ i, Measurable (Y i)) →
    ProbabilityTheory.iIndepFun Y P → (∀ i, P.map (Y i) = tailLaw logDensity) →
    Tendsto (fun n : ℕ => P {ω | (leastCount logDensity (fun i : Fin n => Y i ω) : ℝ) <
        c * (n / Real.log n)}) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n / Real.log n) / 2) ≤
        ∫⁻ ω, (leastCount logDensity (fun i : Fin n => Y i ω) : ℝ≥0∞) ∂P := by
  obtain ⟨c, hc, h⟩ := log_counts
  exact ⟨c, hc, fun hY hi hl => iid_counts logDensity_density h hY hi hl⟩

end OracleCount
