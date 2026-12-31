import CountCurve.Critical
import CountCurve.WideRegime

/-! # Least widths of order n^(-1/3), once the gaps settle -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber GeneralPilot

theorem ratio_critical {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {w τ : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw0 : Tendsto w l (𝓝 0)) (hτ : ∀ i, 0 ≤ τ i)
    (hτ0 : Tendsto (fun i => N i * w i * τ i) l (𝓝 0)) {l₀ Λ : ℝ} (hl : 0 < l₀)
    (hlow : ∀ᶠ i in l, l₀ ≤ N i * w i ^ 3) (hup : ∀ᶠ i in l, N i * w i ^ 3 ≤ Λ)
    {c : ∀ i, ∀ k : Numbers (w i), (Fin (N i) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ i, Fits (w i) (τ i) (c i)) {K : ∀ i, (Fin (N i) → ℝ) → Numbers (w i)}
    (hK : ∀ i, PerfectChoice f (c i) (K i))
    (hset : ∀ δ > 0, ∀ ε > 0, ∀ᶠ i in l, Settled f (c i) δ ε) :
    Tendsto (fun i => meanChoice f (c i) (K i) / meanHindsight f (c i)) l (𝓝 1) := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  have good : ∀ᶠ i in l, w i ≤ w₀ ∧ 2 ≤ N i ∧ l₀ ≤ N i*w i*w i^2 ∧ Scale (N i) (w i) (τ i) (max Λ 0) := by
    have hbig : ∀ᶠ i in l, w i^2 < l₀/2 := by
      have := hw0.pow 2
      rw [zero_pow two_ne_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hw0.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      hw0.eventually (gt_mem_nhds hw₀), hlow, hup, hbig,
      hτ0.eventually (gt_mem_nhds zero_lt_one)] with i h1 h2 h3 h4 h5 h6
    have hp := hw i
    have hN : (0:ℝ) ≤ N i := Nat.cast_nonneg _
    have e : (N i:ℝ)*w i^3 = N i*w i*w i^2 := by ring
    rw [e] at h3 h4
    have h7 : 2 ≤ N i*w i := by
      by_contra hlt
      nlinarith [mul_nonneg hN hp.le, sq_nonneg (w i)]
    refine ⟨h2.le, ?_, h3, hp, h1.le, by linarith, hτ i, h6.le, h4.trans (le_max_left _ _)⟩
    have : (2:ℝ) ≤ N i := by nlinarith
    exact_mod_cast this
  let Λ' := max Λ 0
  have hΛ : 0 ≤ Λ' := le_max_right _ _
  let e := 1/(4*(1+C/a))
  let B := 2*(4*C/e + 8*C + 4*(C/e+e*C)*(2*C+2) + 4*e*C + 8*e*Λ' + 8*C*Λ' + 1)
  have he : 0 < e := by positivity
  have hB : 0 < B := by positivity
  let Q := (2 + B*(2*C+3) + B^2*(2*C+2)/(a*l₀))/(a*l₀)
  have hQ : 0 < Q := by positivity
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [good] with i ⟨h2, h4, _, hs⟩
    obtain ⟨R, Z, H⟩ := hctl (N i) h4 (w i) (hw i) h2 hs.one
    obtain ⟨g1, g2⟩ := H.hindsight_ge h.h1 (hw i) hC ha (hc i) (hK i).meas (hτ i)
    have hpos : 0 < meanHindsight f (c i) := (mul_pos ha (pow_pos (hw i) 2)).trans_le g1
    exact hb.trans_le ((one_le_div hpos).mpr g2)
  let δ := (b-1)/(2*Q)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hb) (by positivity)
  let M := 4*(3*C + C*Λ'/δ^2 + Λ')
  have hM : 0 < M := by positivity
  let t := min (min (1/2) δ) (δ/(3 + 2*M*(4*C+6)))
  have ht : 0 < t := by positivity
  have t1 : t ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : (3 + 2*M*(4*C+6))*t ≤ δ := by
    have := min_le_right (min (1/2) δ) (δ/(3 + 2*M*(4*C+6)))
    change t ≤ _ at this
    rw [le_div_iff₀ (by positivity)] at this; linarith
  filter_upwards [good, hset δ hδ (t^2) (by positivity)] with i ⟨h2, h4, h5, hs⟩ hsi
  obtain ⟨R, Z, H⟩ := hctl (N i) h4 (w i) (hw i) h2 hs.one
  obtain ⟨g1, g2⟩ := H.hindsight_ge h.h1 (hw i) hC ha (hc i) (hK i).meas (hτ i)
  obtain ⟨B', hB', hBe, hBX⟩ := loss_env H h.h1 hC ha hs (hc i) (hK i) hΛ
  obtain rfl : B' = B := hBe
  have g3 := settled_regret H h.h1 hC ha hs (hc i) (hK i) hΛ hl h5 hB hBX hδ ht t1 rfl t3 t2 hsi
  have hpos : 0 < meanHindsight f (c i) := (mul_pos ha (pow_pos (hw i) 2)).trans_le g1
  have hs0 : 0 < N i*w i := zero_lt_one.trans_le hs.one
  rw [div_lt_iff₀ hpos]
  change N i*w i*(meanChoice f (c i) (K i) - meanHindsight f (c i)) ≤ _ at g3
  change a*w i^2 ≤ meanHindsight f (c i) at g1
  have e1 : (2 + B*(2*C+3) + B^2*(2*C+2)/(a*l₀))*δ = (b-1)/2*(a*l₀) := by
    simp only [δ, Q]; field_simp
  rw [e1] at g3
  have h6 : a*l₀ ≤ N i*w i*meanHindsight f (c i) := by
    calc _ ≤ a*(N i*w i*w i^2) := by gcongr
      _ = N i*w i*(a*w i^2) := by ring
      _ ≤ _ := by gcongr
  have h7 : N i*w i*(meanChoice f (c i) (K i) - meanHindsight f (c i)) ≤
      N i*w i*((b-1)/2*meanHindsight f (c i)) := by
    refine g3.trans ?_
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (b-1)/2 by linarith)
    linarith
  have h8 := le_of_mul_le_mul_left h7 hs0
  nlinarith [mul_pos (sub_pos.mpr hb) hpos]

end OracleCount.CountCurve
