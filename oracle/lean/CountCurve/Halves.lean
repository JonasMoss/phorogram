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
  let Λ := r^3+1
  let l₀ := r^3/2
  have hr3 : 0 < r^3 := by positivity
  have hΛ : 0 ≤ Λ := by positivity
  have hl : 0 < l₀ := by positivity
  -- the rows
  have rowW : ∀ ε > 0, ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ ε ∧ 2 ≤ N i ∧ l₀ ≤ N i*w i*w i^2 ∧
      (w i ≤ 1/2 → Scale (N i) (w i) (τ i) Λ) := fun ε hε => by
    filter_upwards [tN.eventually (width_window hr hε hW), ((cube_limit hW).comp tN).eventually
      (Icc_mem_nhds (show l₀ < r^3 from half_lt_self hr3) (lt_add_one _)),
      hτ0.eventually (gt_mem_nhds zero_lt_one)] with i h1 h2 h3
    simp only [Function.comp, eW] at h1 h2
    have e : (N i:ℝ)*w i^3 = N i*w i*w i^2 := by ring
    rw [e] at h2
    exact ⟨h1.2.1, h1.2.2.1, h1.1, h2.1, fun hle => ⟨h1.2.1, hle, h1.2.2.2.1, hτ i, h3.le, h2.2⟩⟩
  have rowV : ∀ ε > 0, ∀ᶠ i in atTop, 0 < v i ∧ v i ≤ ε ∧ 2 ≤ β i ∧
      (v i ≤ 1/2 → Scale (β i) (v i) (σ i) Λ) := fun ε hε => by
    filter_upwards [tβ.eventually (width_window hr hε hV), ((cube_limit hV).comp tβ).eventually
      (Icc_mem_nhds (show l₀ < r^3 from half_lt_self hr3) (lt_add_one _)),
      hσ0.eventually (gt_mem_nhds zero_lt_one)] with i h1 h2 h3
    simp only [Function.comp, eV] at h1 h2
    have e : (β i:ℝ)*v i^3 = β i*v i*v i^2 := by ring
    rw [e] at h2
    exact ⟨h1.2.1, h1.2.2.1, h1.1, fun hle => ⟨h1.2.1, hle, h1.2.2.2.1, hσ i, h3.le, h2.2⟩⟩
  have hw1 : 0 < min w₀ (1/2) := by positivity
  let e := 1/(32*(1 + C*Λ/(a*l₀)))
  have he : 0 < e := by positivity
  let B := 8*C/e + 4*C + 12*C*Λ + Λ + 1
  have hB : 0 < B := by positivity
  let M := 9*(2*C+2)
  have hM : 0 < M := by positivity
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [rowW _ hw1] with i ⟨p, h2, h4, _, hsc⟩
    obtain ⟨h2, h2'⟩ := le_min_iff.mp h2
    have hsc := hsc h2'
    obtain ⟨R, Z, H⟩ := hctl (N i) h4 (w i) p h2 hsc.one
    obtain ⟨g1, g2⟩ := H.hindsight_ge h.h1 p hC ha (hc i) (hK i).meas (hτ i)
    have hpos : 0 < meanHindsight f (c i) := (mul_pos ha (pow_pos p 2)).trans_le g1
    exact hb.trans_le ((one_le_div hpos).mpr g2)
  let η := (b-1)/2*(a*l₀)/3
  have hη : 0 < η := by have := sub_pos.mpr hb; positivity
  let q := η/(B*M)
  have hq : 0 < q := by positivity
  let δ := min 1 (η*q*(a*l₀)/(B*(B*M)))
  have hδ : 0 < δ := by positivity
  let t := η/(6 + 5*B/q)
  have ht : 0 < t := by positivity
  obtain ⟨G, κ, ρ, hκ, hρ, hset⟩ := settle_family h hne hr (ι := Bool)
    (w := fun i => cond i W V) (fun i => by cases i <;> assumption) (half_pos hδ) ht
  have hset₁ := tN.eventually (hset true)
  have hset₂ := tβ.eventually (hset false)
  have hcr := tβ.eventually (cross_likely h hne hr hV (half_pos hδ) ht ht)
  have hmin : 0 < min (min w₀ (1/2)) (min ρ (δ/2)) := by positivity
  filter_upwards [rowW _ hw1, rowV _ hmin, hset₁, hset₂, hcr, hτ0.eventually (gt_mem_nhds hκ),
    hσ0.eventually (gt_mem_nhds hκ)] with i ⟨p, h2, h4, h5, hsc⟩ ⟨p', h2', h4', hsc'⟩ s1 s2 s3 k1 k2
  obtain ⟨h2, h3⟩ := le_min_iff.mp h2
  obtain ⟨h2', h3'⟩ := le_min_iff.mp h2'
  obtain ⟨h2', h6⟩ := le_min_iff.mp h2'
  obtain ⟨h7, h8⟩ := le_min_iff.mp h3'
  dsimp only [cond] at s1 s2
  rw [eW] at s1
  rw [eV] at s2 s3
  have hsc := hsc h3
  have hsc' := hsc' h6
  obtain ⟨R, Z, H⟩ := hctl (N i) h4 (w i) p h2 hsc.one
  obtain ⟨R', Z', H'⟩ := hctl (β i) h4' (v i) p' h2' hsc'.one
  obtain ⟨g1, g2⟩ := H.hindsight_ge h.h1 p hC ha (hc i) (hK i).meas (hτ i)
  have := sampleLaw_prob h.h1 (N i)
  have hBX := halves_env H H' h.h1 hC ha hsc hsc' (hs i) (hc i) (hd i) (hm i) (e := e) rfl (hK i)
    hΛ hl h5
  have full : (sampleLaw f (N i)).real (unsettled f (c i) (fun k => G (m i k*v i)) δ t) ≤ t := by
    refine (measureReal_mono ?_).trans (s1 _ _ (hc i) (hτ i) k1.le (fun k => m i k*v i)
      fun k => (hm i k).trans h7)
    rintro X ⟨k, j, hk, hj, hkj⟩
    exact ⟨k, j, by linarith, by linarith, hkj⟩
  have g3 := halves_regret H H' h.h1 hC ha hsc hsc' (hs i) (hc i) (hd i) (hm i) (hK i) hl h5 hB hBX
    hδ ht hq h8 full (s2 _ _ (hd i) (hσ i) k2.le (fun j => j*v i) fun k => by
      rw [sub_self, abs_zero]; exact hρ.le) (s3 _ _ (hd i) hsc'.small)
  have hpos : 0 < meanHindsight f (c i) := (mul_pos ha (pow_pos p 2)).trans_le g1
  have hs0 : 0 < N i*w i := zero_lt_one.trans_le hsc.one
  rw [div_lt_iff₀ hpos]
  change N i*w i*(meanChoice f (c i) (K i) - meanHindsight f (c i)) ≤ _ at g3
  change a*w i^2 ≤ meanHindsight f (c i) at g1
  have e1 : 6*t + B*(q*M + (5*t + B*M/(a*l₀/δ^2))/q) ≤ (b-1)/2*(a*l₀) := by
    have u1 : B*(q*M) = η := by simp only [q]; field_simp
    have u2 : 6*t + B*(5*t/q) = η := by
      simp only [t]; field_simp
    have u3 : B*(B*M/(a*l₀/δ^2)/q) ≤ η := by
      have d1 : δ ≤ 1 := min_le_left _ _
      have d2 : δ ≤ η*q*(a*l₀)/(B*(B*M)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at d2
      have d3 : δ^2 ≤ δ := by nlinarith
      have e2 : B*(B*M/(a*l₀/δ^2)/q) = δ^2*(B*(B*M))/(q*(a*l₀)) := by field_simp
      rw [e2, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right d3 (show 0 ≤ B*(B*M) by positivity)
      linarith
    have e3 : 6*t + B*(q*M + (5*t + B*M/(a*l₀/δ^2))/q) =
        B*(q*M) + (6*t + B*(5*t/q)) + B*(B*M/(a*l₀/δ^2)/q) := by ring
    have e4 : (b-1)/2*(a*l₀) = η + η + η := by simp only [η]; ring
    rw [e3, e4]; linarith
  have h6 : a*l₀ ≤ N i*w i*meanHindsight f (c i) := by
    calc _ ≤ a*(N i*w i*w i^2) := by gcongr
      _ = N i*w i*(a*w i^2) := by ring
      _ ≤ _ := by gcongr
  have h7 : N i*w i*(meanChoice f (c i) (K i) - meanHindsight f (c i)) ≤
      N i*w i*((b-1)/2*meanHindsight f (c i)) := by
    refine (g3.trans e1).trans ?_
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (b-1)/2 by linarith)
    linarith
  have h8 := le_of_mul_le_mul_left h7 hs0
  nlinarith [mul_pos (sub_pos.mpr hb) hpos]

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
