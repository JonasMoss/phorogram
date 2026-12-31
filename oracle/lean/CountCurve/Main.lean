import CountCurve.Settle
import CountCurve.CriticalRegime

/-! # The perfect correction for the number of bins matches hindsight -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber GeneralPilot FrequencyRule

/-- Along a sequence of sample sizes with n^(1/3) w → a > 0. -/
theorem ratio_along {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {w τ : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0)) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n * w n * τ n) atTop (𝓝 0))
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}
    (hK : ∀ n, PerfectChoice f (c n) (K n)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℝ} (ha : 0 < a)
    (hlim : Tendsto (fun i => (φ i:ℝ)^(1/3:ℝ) * w (φ i)) atTop (𝓝 a)) :
    Tendsto (fun i => meanChoice f (c (φ i)) (K (φ i)) / meanHindsight f (c (φ i))) atTop (𝓝 1) := by
  classical
  have ht := hφ.tendsto_atTop
  -- widths for all sample sizes, with the same limit
  let v : ℕ → ℝ := fun n => if n ∈ range φ then w n else a * (n:ℝ)^(-(1/3):ℝ)
  have hv : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * v n) atTop (𝓝 a) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨max (φ I) 1, fun n hn => ?_⟩
    by_cases hr : n ∈ range φ
    · obtain ⟨i, rfl⟩ := hr
      simp only [v, mem_range_self, ite_true]
      exact hI i (hφ.le_iff_le.mp ((le_max_left _ _).trans hn))
    · have p : (0:ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
      have e : (n:ℝ)^(1/3:ℝ) * v n = a := by
        simp only [v, hr, ite_false]
        rw [mul_left_comm, ← Real.rpow_add p]; norm_num
      rw [e, dist_self]; exact hε
  have hcube := (cube_limit hv).comp ht
  have e : ∀ i, v (φ i) = w (φ i) := fun i => by simp [v]
  simp only [Function.comp_def, e] at hcube
  refine ratio_critical h hne (N := φ) (w := w ∘ φ) (τ := τ ∘ φ) (fun i => hw _) (hw0.comp ht)
    (fun i => hτ _) (hτ0.comp ht) (l₀ := a^3/2) (Λ := a^3+1) (by positivity)
    ((hcube.eventually (lt_mem_nhds (half_lt_self (by positivity)))).mono fun i hi => hi.le)
    ((hcube.eventually (gt_mem_nhds (lt_add_one _))).mono fun i hi => hi.le)
    (fun i => hc _) (fun i => hK _) ?_
  intro δ hδ ε hε
  obtain ⟨κ, hκ, hset⟩ := settle h hne ha hv hδ hε
  filter_upwards [ht.eventually hset, (hτ0.comp ht).eventually (gt_mem_nhds hκ)] with i h1 h2
  rw [e] at h1
  exact h1 _ _ (hc _) (hτ _) h2.le

/-- **The perfect correction matches hindsight at least widths from order n^(-1/3) on.** Draw n
observations independently from a positive nonconstant C¹ density f on [0,1]. Let the least width
w tend to zero and be at least a fixed multiple of n^(-1/3). For every k with k w ≤ 1 fit k bins
of width at least w, with a training score within τ of the least possible, where n w τ → 0. Let K
minimise the training score plus its exact mean gap to the test score. Then the mean loss at K,
divided by the mean of the least loss over k, tends to one. -/
theorem perfect_matches {f : ℝ → ℝ} (h : FactorFour.Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {w τ : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0))
    {l : ℝ} (hl : 0 < l) (hlow : ∀ᶠ n : ℕ in atTop, l ≤ (n:ℝ)^(1/3:ℝ) * w n) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n * w n * τ n) atTop (𝓝 0))
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}
    (hK : ∀ n, PerfectChoice f (c n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨φ, hφ, hsφ⟩ := strictMono_subseq_of_tendsto_atTop hs
  let y : ℕ → ℝ := fun i => (s (φ i):ℝ)^(1/3:ℝ) * w (s (φ i))
  have ht := hsφ.tendsto_atTop
  by_cases hb : ∃ b, ∃ᶠ i in atTop, y i ≤ b
  · obtain ⟨b, hb⟩ := hb
    have hfreq : ∃ᶠ i in atTop, y i ∈ Icc l b :=
      (hb.and_eventually (ht.eventually hlow)).mono fun i hi => ⟨hi.2, hi.1⟩
    obtain ⟨a, ha, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq' hfreq
    exact ⟨φ ∘ ψ, ratio_along h hne hw hw0 hτ hτ0 hc hK (hsφ.comp hψ) (hl.trans_le ha.1) hlim⟩
  · push Not at hb
    have hbig : Tendsto y atTop atTop := tendsto_atTop.mpr fun b => by
      have := hb b
      filter_upwards [this] with i hi using hi.le
    refine ⟨φ, ratio_wide h hne (N := s ∘ φ) (w := w ∘ s ∘ φ) (τ := τ ∘ s ∘ φ) (fun i => hw _)
      (hw0.comp ht) (fun i => hτ _) (hτ0.comp ht) ?_ (fun i => hc _) (fun i => hK _)⟩
    refine ((tendsto_pow_atTop three_ne_zero).comp hbig).congr fun i => ?_
    simp only [Function.comp, y, mul_pow]
    rw [← Real.rpow_natCast ((s (φ i):ℝ)^(1/3:ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num

end OracleCount.CountCurve
