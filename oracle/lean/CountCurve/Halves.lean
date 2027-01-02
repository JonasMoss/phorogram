import CountCurve.HalvesLimit
import CountCurve.WideRegime
import CountCurve.Exists

/-! # Two halves of the sample pick the number of bins as well as hindsight -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber GeneralPilot FrequencyRule Penalised Penalised.Local

theorem halves_along {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {N β : ℕ → ℕ} (hN : StrictMono N) (hβ : StrictMono β) {w v τ σ : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hw : Tendsto (fun i => (N i:ℝ)^(1/3:ℝ) * w i) atTop (𝓝 r))
    (hv : Tendsto (fun i => (β i:ℝ)^(1/3:ℝ) * v i) atTop (𝓝 r)) (hτ : ∀ i, 0 ≤ τ i)
    (hτ0 : Tendsto (fun i => N i * w i * τ i) atTop (𝓝 0)) (hσ : ∀ i, 0 ≤ σ i)
    (hσ0 : Tendsto (fun i => β i * v i * σ i) atTop (𝓝 0))
    {c : ∀ i, ∀ k : Numbers (w i), (Fin (N i) → ℝ) → Fin (k + 1) → ℝ}
    {d : ∀ i, ∀ k : Numbers (v i), (Fin (β i) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ i, Fits (w i) (τ i) (c i)) (hd : ∀ i, Fits (v i) (σ i) (d i))
    {m : ∀ i, Numbers (w i) → Numbers (v i)} (hm : ∀ i k, |m i k*v i - k*w i| ≤ v i)
    {s : ∀ i, Fin (β i) ⊕ Fin (β i) → Fin (N i)} (hs : ∀ i, Function.Injective (s i))
    {K : ∀ i, (Fin (N i) → ℝ) → Numbers (w i)}
    (hK : ∀ i, HalvesChoice (c i) (d i) (s i) (m i) (K i)) :
    Tendsto (fun i => meanChoice f (c i) (K i) / meanHindsight f (c i)) atTop (𝓝 1) := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  obtain ⟨W, hW, eW⟩ := fill_widths hN hw
  obtain ⟨V, hV, eV⟩ := fill_widths hβ hv
  have tN := hN.tendsto_atTop
  have tβ := hβ.tendsto_atTop
  have hΛ : 0 ≤ r^3+1 := by positivity
  have hl : 0 < r^3/2 := by positivity
  have hB := lossSize_pos hC ha hΛ hl
  have rowW := fun ε (hε : 0 < ε) => rows_along hN hr hw hτ hτ0 hε
  have rowV := fun ε (hε : 0 < ε) => rows_along hβ hr hv hσ hσ0 hε
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [rowW _ hw₀] with i ⟨h2, h4, _, hsc⟩
    obtain ⟨R, Z, H⟩ := hctl (N i) h4 (w i) hsc.pos h2 hsc.one
    obtain ⟨g1, g2⟩ := H.hindsight_ge h.h1 hsc.pos hC ha (hc i) (hK i).meas (hτ i)
    exact hb.trans_le ((one_le_div ((mul_pos ha (pow_pos hsc.pos 2)).trans_le g1)).mpr g2)
  obtain ⟨q, δ, t, hq, hδ, ht, hsum⟩ := small_total hB (M := 9*(2*C+2)) (by positivity)
    (A := a*(r^3/2)) (by positivity) (η := (b-1)/2*(a*(r^3/2))/3)
    (by have := sub_pos.mpr hb; positivity) (p := 6) (u := 5) (by norm_num) (by norm_num)
  obtain ⟨G, κ, ρ, hκ, hρ, hset⟩ := settle_family h hne hr (ι := Bool)
    (w := fun i => cond i W V) (fun i => by cases i <;> assumption) (half_pos hδ) ht
  have hset₁ := tN.eventually (hset true)
  have hset₂ := tβ.eventually (hset false)
  have hcr := tβ.eventually (cross_likely h hne hr hV (half_pos hδ) ht ht)
  filter_upwards [rowW _ hw₀, rowV (min w₀ (min ρ (δ/2))) (by positivity), hset₁, hset₂, hcr,
    hτ0.eventually (gt_mem_nhds hκ), hσ0.eventually (gt_mem_nhds hκ)]
    with i ⟨h2, h4, h5, hsc⟩ ⟨h2', h4', _, hsc'⟩ s1 s2 s3 k1 k2
  obtain ⟨h2', h3'⟩ := le_min_iff.mp h2'
  obtain ⟨h7, h8⟩ := le_min_iff.mp h3'
  dsimp only [cond] at s1 s2
  rw [eW] at s1
  rw [eV] at s2 s3
  obtain ⟨R, Z, H⟩ := hctl (N i) h4 (w i) hsc.pos h2 hsc.one
  obtain ⟨R', Z', H'⟩ := hctl (β i) h4' (v i) hsc'.pos h2' hsc'.one
  obtain ⟨g1, g2⟩ := H.hindsight_ge h.h1 hsc.pos hC ha (hc i) (hK i).meas (hτ i)
  have := sampleLaw_prob h.h1 (N i)
  have hBX := halves_env H H' h.h1 hC ha hsc hsc' (hs i) (hc i) (hd i) (hm i) (hK i) hΛ hl h5
  have full : (sampleLaw f (N i)).real (unsettled f (c i) (fun k => G (m i k*v i)) δ t) ≤ t := by
    refine (measureReal_mono ?_).trans (s1 _ _ (hc i) (hτ i) k1.le (fun k => m i k*v i)
      fun k => (hm i k).trans h7)
    rintro X ⟨k, j, hk, hj, hkj⟩
    exact ⟨k, j, by linarith, by linarith, hkj⟩
  have g3 := halves_regret H H' h.h1 hC ha hsc hsc' (hs i) (hc i) (hd i) (hm i) (hK i) hl h5 hB hBX
    hδ ht hq h8 full (s2 _ _ (hd i) (hσ i) k2.le (fun j => j*v i) fun k => by
      rw [sub_self, abs_zero]; exact hρ.le) (s3 _ _ (hd i) hsc'.small)
  exact ratio_lt (zero_lt_one.trans_le hsc.one) ha hb hl h5 g1
    (g3.trans (hsum.trans_eq (by ring)))

/-- **Two halves of the sample pick the number of bins as well as hindsight.** Draw n observations
independently from a positive nonconstant C¹ density f on [0,1], and let n^(1/3) w → r > 0. For
every k with k w ≤ 1 fit k bins of width at least w to the sample, with a training score within τ
of the least possible, where n w τ → 0. Take two disjoint parts of the sample of size b → ∞, and
fit each part in the same way with a least width v, where b^(1/3) v → r. For k bins on the sample
use the fits with m k bins on the parts, where m k v is within v of k w. Score each of these two
fits on the other part and on its own part, average the two differences, and multiply by
b v/(n w). Let K minimise the training score plus this correction. Then the mean loss at K,
divided by the mean of the least loss over k, tends to one. -/
theorem halves_match {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) {w v τ σ : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 r))
    (hv : Tendsto (fun n => (b n:ℝ)^(1/3:ℝ) * v n) atTop (𝓝 r)) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n * w n * τ n) atTop (𝓝 0)) (hσ : ∀ n, 0 ≤ σ n)
    (hσ0 : Tendsto (fun n => b n * v n * σ n) atTop (𝓝 0))
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {d : ∀ n, ∀ k : Numbers (v n), (Fin (b n) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (hd : ∀ n, Fits (v n) (σ n) (d n))
    {m : ∀ n, Numbers (w n) → Numbers (v n)} (hm : ∀ n k, |m n k*v n - k*w n| ≤ v n)
    {s : ∀ n, Fin (b n) ⊕ Fin (b n) → Fin n} (hs : ∀ n, Function.Injective (s n))
    {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}
    (hK : ∀ n, HalvesChoice (c n) (d n) (s n) (m n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨φ, hφ, huφ⟩ := strictMono_subseq_of_tendsto_atTop hu
  obtain ⟨ψ, hψ, hbψ⟩ := strictMono_subseq_of_tendsto_atTop (hb.comp huφ.tendsto_atTop)
  have hN : StrictMono (u ∘ φ ∘ ψ) := huφ.comp hψ
  have ht := hN.tendsto_atTop
  exact ⟨φ ∘ ψ, halves_along h hne hN hbψ hr (w := w ∘ u ∘ φ ∘ ψ) (v := v ∘ u ∘ φ ∘ ψ)
    (τ := τ ∘ u ∘ φ ∘ ψ) (σ := σ ∘ u ∘ φ ∘ ψ) (hw.comp ht) (hv.comp ht) (fun i => hτ _)
    (hτ0.comp ht) (fun i => hσ _) (hσ0.comp ht) (fun i => hc _) (fun i => hd _) (fun i => hm _)
    (fun i => hs _) (fun i => hK _)⟩

end OracleCount.CountCurve
