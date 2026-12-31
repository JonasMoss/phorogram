import CountCurve.Regret

/-! # Least widths of larger order than n^(-1/3)

Here the loss is of order w², and the gaps deviate from their means by less. So the perfect
correction matches hindsight, for every sequence of sample sizes with n w³ → ∞. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber GeneralPilot

/-- The mean loss of the choice K, and the mean loss of hindsight. -/
def meanChoice (f : ℝ → ℝ) {n : ℕ} {w : ℝ} (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : (Fin n → ℝ) → Numbers w) : ℝ := ∫ X, listLoss f c (K X) X ∂sampleLaw f n

def meanHindsight (f : ℝ → ℝ) {n : ℕ} {w : ℝ}
    (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) : ℝ :=
  ∫ X, hindsight f c X ∂sampleLaw f n

theorem ratio_wide {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {w τ : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw0 : Tendsto w l (𝓝 0)) (hτ : ∀ i, 0 ≤ τ i)
    (hτ0 : Tendsto (fun i => N i * w i * τ i) l (𝓝 0))
    (hbig : Tendsto (fun i => N i * w i ^ 3) l atTop)
    {c : ∀ i, ∀ k : Numbers (w i), (Fin (N i) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ i, Fits (w i) (τ i) (c i)) {K : ∀ i, (Fin (N i) → ℝ) → Numbers (w i)}
    (hK : ∀ i, PerfectChoice f (c i) (K i)) :
    Tendsto (fun i => meanChoice f (c i) (K i) / meanHindsight f (c i)) l (𝓝 1) := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  have good : ∀ᶠ i in l, w i ≤ 1 ∧ w i ≤ w₀ ∧ 1 ≤ N i * w i ∧ 2 ≤ N i := by
    filter_upwards [hw0.eventually (gt_mem_nhds zero_lt_one), hw0.eventually (gt_mem_nhds hw₀),
      hbig.eventually_ge_atTop 2] with i h1 h2 h3
    have hp := hw i
    have hN : (0:ℝ) ≤ N i := Nat.cast_nonneg _
    have h4 : (N i:ℝ) * w i ^ 3 ≤ N i * w i := by
      refine mul_le_mul_of_nonneg_left ?_ hN
      calc w i ^ 3 = w i * w i^2 := by ring
        _ ≤ w i * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp.le h1.le) hp.le
        _ = _ := mul_one _
    refine ⟨h1.le, h2.le, by linarith, ?_⟩
    have h5 : (2:ℝ) ≤ N i := by nlinarith
    exact_mod_cast h5
  let φ := fun e : ℝ => (1 + 2*e*(1+C/a) + 8*e/a) / (1 - 2*e*(1+C/a))
  have hφ : Tendsto φ (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt
        (fun e : ℝ => (1 + 2*e*(1+C/a) + 8*e/a) / (1 - 2*e*(1+C/a))) 0 := by
      fun_prop (disch := simp)
    have h1 := this.tendsto
    simp only [mul_zero, zero_mul, zero_div, add_zero, sub_zero, div_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), 2*e*(1+C/a) < 1 := by
    have : Tendsto (fun e : ℝ => 2*e*(1+C/a)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun e : ℝ => 2*e*(1+C/a)) 0 := by fun_prop
      have h2 := h1.tendsto
      simp only [mul_zero, zero_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds zero_lt_one)
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [good] with i ⟨_, h2, h3, h4⟩
    obtain ⟨R, Z, H⟩ := hctl (N i) h4 (w i) (hw i) h2 h3
    obtain ⟨g1, g2⟩ := H.hindsight_ge h.h1 (hw i) hC ha (hc i) (hK i).meas (hτ i)
    have hpos : 0 < meanHindsight f (c i) :=
      (mul_pos ha (pow_pos (hw i) 2)).trans_le g1
    exact hb.trans_le ((one_le_div hpos).mpr g2)
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ := (((hφ.eventually (gt_mem_nhds hb)).and hsmall).and
    self_mem_nhdsWithin).exists
  have he : 0 < e := h3
  let ρ := fun i => (8*C/e+4*e*C)*√C/a * (N i * w i^3)⁻¹ +
    4*e*C/a * ((N i * w i * τ i) * (N i * w i^3)⁻¹)
  have hρ : Tendsto ρ l (𝓝 0) := by
    have hinv := hbig.inv_tendsto_atTop
    have := (hinv.const_mul ((8*C/e+4*e*C)*√C/a)).add ((hτ0.mul hinv).const_mul (4*e*C/a))
    rw [mul_zero, mul_zero, mul_zero, add_zero] at this
    exact this
  have hlim : Tendsto (fun i => ((1 + 2*e*(1+C/a) + 8*e/a) + ρ i)/(1 - 2*e*(1+C/a))) l (𝓝 (φ e)) := by
    simpa using (hρ.const_add (1 + 2*e*(1+C/a) + 8*e/a)).div_const (1 - 2*e*(1+C/a))
  filter_upwards [good, hlim.eventually (gt_mem_nhds h1)] with i ⟨_, h5, h6, h7⟩ h8
  refine lt_of_le_of_lt ?_ h8
  obtain ⟨R, Z, H⟩ := hctl (N i) h7 (w i) (hw i) h5 h6
  obtain ⟨g1, g2⟩ := H.hindsight_ge h.h1 (hw i) hC ha (hc i) (hK i).meas (hτ i)
  have g3 := H.mean_le h.h1 (hw i) hC ha (hc i) (hK i).meas (hτ i) (by omega) he
  have hwi := hw i
  have hNi : (0:ℝ) < N i := by exact_mod_cast (show 0 < N i by omega)
  have hpos : 0 < meanHindsight f (c i) := (mul_pos ha (pow_pos hwi 2)).trans_le g1
  rw [div_le_div_iff₀ hpos (by linarith)]
  change a*w i^2 ≤ meanHindsight f (c i) at g1
  have hρ0 : 0 ≤ ρ i := by
    have := hτ i
    simp only [ρ]; positivity
  have key : (8*C/e+4*e*C)*(√C/(N i*w i)) + 4*e*C*τ i + 8*e*w i^2 =
      (8*e/a + ρ i)*(a*w i^2) := by
    simp only [ρ]; field_simp; ring
  have := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 8*e/a + ρ i by positivity)
  change (1 - 2*e*(1+C/a))*meanChoice f (c i) (K i) ≤
    (1 + 2*e*(1+C/a))*meanHindsight f (c i) + _ + _ + _ at g3
  linarith

end OracleCount.CountCurve
