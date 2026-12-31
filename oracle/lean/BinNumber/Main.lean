import BinNumber.Exists

/-! # Corollary 3 of oracle/entries/bin-number.md

One spline score picks the number of fitted bins at every least width w, however w depends on n.
The proof is in Lists.lean, for any list of fitted histograms. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.BinNumber
open GeneralPilot SharpRisk ClassRule

variable {f : ℝ → ℝ}

/-- The numbers of bins that are possible when every bin has width at least w. -/
abbrev Numbers (w : ℝ) := {k : ℕ // 1 ≤ k ∧ k * w ≤ 1}

theorem numbers_finite {w : ℝ} (hw : 0 < w) : Finite (Numbers w) := by
  have h : {k : ℕ | 1 ≤ k ∧ k * w ≤ 1} ⊆ Set.Iic ⌊1/w⌋₊ := fun k hk =>
    Nat.le_floor ((le_div_iff₀ hw).mpr hk.2)
  exact ((Set.finite_Iic _).subset h).to_subtype

/-- One bin has a fixed loss of finite mean, so hindsight has a finite mean. -/
theorem hindsight_integrable (h : H1Density f) {n : ℕ} (hn : 0 < n) {w : ℝ}
    (hw : 0 < w ∧ w ≤ 1) {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ k, Measurable (c k)) (hC : ∀ k X, WideCuts w (c k X)) :
    Integrable (hindsight f c) (sampleLaw f n) := by
  have hC' (k X) := (hC k X).cuts hw.1
  let o : Numbers w := ⟨1, le_rfl, by simpa using hw.2⟩
  have h1 (X) : c o X = c o 0 := by
    funext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · rw [(hC o X).first, (hC o 0).first]
    · have : i.succ = Fin.last 1 := by rw [Subsingleton.elim i 0]; rfl
      rw [this]; exact (hC o X).last.trans (hC o 0).last.symm
  have h2 : Integrable (listLoss f c o) (sampleLaw f n) := by
    have e : listLoss f c o = fun X => histLoss f X (cutBins (c o 0)) :=
      funext fun X => by rw [listLoss, h1 X]
    rw [e]
    exact histLoss_integrable h hn (hC' o 0).free
  have h0 (X k) : 0 ≤ listLoss f c k X := histLoss_nonneg _ _ _
  refine h2.mono' (Measurable.iInf fun k =>
    loss_meas_fixed (h1_cont h) (hc k) (hC' k)).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ hindsight f c X from Real.iInf_nonneg (h0 X))]
  exact ciInf_le ⟨0, forall_mem_range.mpr (h0 X)⟩ o

/-- **One spline score picks the number of bins at every least width.** Draw n observations
independently from a density f in H¹[0,1] that is not uniform. Let 0 < w ≤ 1 depend on n in any
way. For every k with k w ≤ 1 let c k give the cuts of a k-bin histogram with bins of width at
least w whose training score is within τ of the least possible. Let K be the number of bins whose
histogram is closest to the cross-validated linear spline of the same sample. Then the mean loss
at K, divided by the mean of the least loss over k, tends to one. -/
theorem spline_count (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {w τ : ℕ → ℝ}
    (hw : ∀ n, 0 < w n ∧ w n ≤ 1)
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n k, Measurable (c n k)) (hb : ∀ n k X, NearBest (w n) (τ n) X (c n k X))
    {K : ∀ n, (Fin n → ℝ) → Numbers (w n)} (hK : ∀ n, ClosestToSpline (c n) (K n)) :
    (∀ᶠ n in atTop, Integrable (fun X => listLoss f (c n) (K n X) X) (sampleLaw f n)) ∧
    Tendsto (fun n => (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  have I (n) : Nonempty (Numbers (w n)) := ⟨⟨1, le_rfl, by simpa using (hw n).2⟩⟩
  exact list_attains h hne hc (fun n k X => (hb n k X).wide.cuts (hw n).1)
    ((eventually_gt_atTop 0).mono fun n hn =>
      hindsight_integrable h hn (hw n) (hc n) fun k X => (hb n k X).wide) hK

/-- The distance to q is a corrected training score. The correction is the gap between the training
and the test score of this sample, with q in place of f. -/
theorem distance_eq {n : ℕ} (X : Fin n → ℝ) (B : Bins) {q : ℝ → ℝ} (hq : MemLp q 2 unitVol) :
    histLoss q X B = FrequencyRule.score X B + (∫ x in (0:ℝ)..1, q x ^ 2) +
      2 * ((∑ i, histogram X B (X i)) / n - ∫ x in (0:ℝ)..1, histogram X B x * q x) := by
  have hg := histogram_memLp X B
  have h1 : IntervalIntegrable (fun x => histogram X B x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg.integrable_sq
  have h2 : IntervalIntegrable (fun x => q x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hq.integrable_sq
  have h3 : IntervalIntegrable (fun x => histogram X B x * q x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hg.integrable_mul hq)
  have e : histLoss q X B = ∫ x in (0:ℝ)..1,
      (histogram X B x ^ 2 - 2 * (histogram X B x * q x) + q x ^ 2) :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [e, intervalIntegral.integral_add (h1.sub (h3.const_mul 2)) h2,
    intervalIntegral.integral_sub h1 (h3.const_mul 2), intervalIntegral.integral_const_mul,
    FrequencyRule.score]
  ring

/-- Fits and choices as in `spline_count` exist, for all widths and all tolerances τ > 0. -/
theorem exists_fits {w τ : ℕ → ℝ} (hw : ∀ n, 0 < w n ∧ w n ≤ 1) (hτ : ∀ n, 0 < τ n) :
    ∃ (c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ)
      (K : ∀ n, (Fin n → ℝ) → Numbers (w n)), (∀ n k, Measurable (c n k)) ∧
      (∀ n k X, NearBest (w n) (τ n) X (c n k X)) ∧ ∀ n, ClosestToSpline (c n) (K n) := by
  choose c hc hb using fun n (k : Numbers (w n)) =>
    exists_nearBest n (hw n).1 k.2.1 k.2.2 (hτ n)
  have I (n) : Nonempty (Numbers (w n)) := ⟨⟨1, le_rfl, by simpa using (hw n).2⟩⟩
  have J (n) := numbers_finite (hw n).1
  choose K hK using fun n =>
    exists_closest (hc n) fun k X => (hb n k X).wide.cuts (hw n).1
  exact ⟨c, K, hc, hb, hK⟩

/-- The density 1/2 + x satisfies the hypotheses on f. -/
theorem linear_example : H1Density (fun x => 1/2 + x) ∧ ∃ x ∈ Icc (0:ℝ) 1, 1/2 + x ≠ 1 := by
  have hs : ContDiff ℝ 1 fun x : ℝ => 1/2 + x := by fun_prop
  refine ⟨⟨hs.contDiffOn.absolutelyContinuousOnInterval, ?_, fun x hx => by linarith [hx.1], ?_⟩,
    0, by simp, by norm_num⟩
  · exact ((hs.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _
  · rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num

end OracleCount.BinNumber
