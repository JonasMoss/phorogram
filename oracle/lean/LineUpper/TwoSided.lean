module

public import LineUpper.Rates

/-! Two-sided theorems on the line: least count from below, greatest count from above. -/

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {p : ℝ}

/-- Markov's inequality with the upper mean, for the outer measure. -/
theorem measure_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : Ω → ℕ} {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : ∀ x, m x ≤ N) :
    P {x | t ≤ m x} ≤ ENNReal.ofReal (upperMean P m/t) := by
  refine ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg (upperMean_nonneg _ _) ht.le) |>.mpr ?_
  rw [le_div_iff₀ ht]
  refine le_csInf ⟨_, fun _ => N, integrable_const _, ae_of_all _ fun x => Nat.cast_le.mpr (hN x), rfl⟩ ?_
  rintro _ ⟨V, hV, hm, rfl⟩
  have h0 : 0 ≤ᵐ[P] V := hm.mono fun x hx => (Nat.cast_nonneg _).trans hx
  have h1 := mul_meas_ge_le_integral_of_nonneg h0 hV t
  have h2 : (P {x | t ≤ m x}).toReal ≤ P.real {x | t ≤ V x} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hm] with x hx h3 using le_trans h3 hx
  nlinarith

/-- The counts of the density f have exact order r: the least count is at least c r n with
probability tending to one and in mean, and the mean of the greatest count is at most C r n. The
lower mean is a lower integral and the upper mean an upper integral, so no measurability is used. -/
def ExactOrder (f : ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    Tendsto (fun n : ℕ => sampleLaw n (tailLaw f) {X | (leastCount f X:ℝ) < c*r n}) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c/2*r n) ≤ ∫⁻ X, (leastCount f X:ℝ≥0∞) ∂sampleLaw n (tailLaw f) ∧
      upperMean (sampleLaw n (tailLaw f)) (leastCount f) ≤
        upperMean (sampleLaw n (tailLaw f)) (greatestCount f) ∧
      upperMean (sampleLaw n (tailLaw f)) (greatestCount f) ≤ C*r n ∧
      ∀ K : ℝ, 0 < K → 0 < r n →
        sampleLaw n (tailLaw f) {X | K*r n ≤ greatestCount f X} ≤ ENNReal.ofReal (C/K)

theorem exactOrder_of (hf : SquareDensity f) {r : ℕ → ℝ}
    (hl : ∃ c > 0, Tendsto (fun n : ℕ => sampleLaw n (tailLaw f) {X | (leastCount f X:ℝ) < c*r n})
      atTop (𝓝 0))
    (hu : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, CountBound f n univ (C*r n)) : ExactOrder f r := by
  have := hf.prob
  obtain ⟨c, hc, h⟩ := hl
  obtain ⟨C, hC, hu⟩ := hu
  refine ⟨c, C, hc, hC, h, ?_⟩
  filter_upwards [mean_ge_of_prob (fun n => sampleLaw n (tailLaw f)) h, hu] with n h1 h2
  have h3 := h2.greatest
  have hN (X : Fin n → ℝ) := (lineCounts_range f X).2.2.2
  refine ⟨by rwa [div_mul_eq_mul_div], upperMean_mono hN fun X => (lineCounts_range f X).2.2.1, h3,
    fun K hK hr => (measure_ge_le (by positivity) hN).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_le_div_iff₀ (by positivity) hK]
  nlinarith

/-- **Exact order n^{1/p}** for the density proportional to 1/(s (log s)^p), 1 < p < 3/2. -/
theorem power_order (hp : 1 < p) (hp2 : p < 3/2) :
    ExactOrder (powerDensity p) fun n => (n:ℝ)^(1/p) := by
  obtain ⟨C, hC, h⟩ := power_upper hp hp2
  exact exactOrder_of (powerDensity_density hp) (power_counts hp) ⟨C, hC, Eventually.of_forall h⟩

/-- **Exact order n/log n** for the density proportional to 1/(s log s (log log s)²). -/
theorem log_order : ExactOrder logDensity fun n => n/Real.log n :=
  exactOrder_of logDensity_density log_counts log_upper

/-- **Exact order n/log_k n** for the k-th density of the ladder, k ≥ 1, with the k-fold logarithm. -/
theorem ladder_order {k : ℕ} (hk : 1 ≤ k) :
    ExactOrder (ladderDensity k) fun n => n/Real.log^[k] n :=
  exactOrder_of (ladder_nice k).density (ladder_counts hk) (ladder_upper hk)

end OracleCount
