import HoldOut.Choose
import HoldOut.Narrow
import HoldOut.Middle
import HoldOut.Wide
import CountCurve.Exists

/-! # Plain hold-out matches hindsight on the full sample -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve

variable {f : ℝ → ℝ} {b v : ℕ → ℕ} {w τ : ℕ → ℝ}
  {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
  {a : ∀ n, ∀ k : Numbers (w n), (Fin (b n) → ℝ) → Fin (k + 1) → ℝ}

/-- A limit for all widths follows from the three regimes. -/
theorem regimes (hw : ∀ n, 0 < w n) {q : ℕ → ℝ} {l : Filter ℝ}
    (H1 : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun i => (φ i:ℝ)^(1/3:ℝ)*w (φ i)) atTop (𝓝 0) →
      Tendsto (fun i => q (φ i)) atTop l)
    (H2 : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ α > 0, Tendsto (fun i => (φ i:ℝ)^(1/3:ℝ)*w (φ i)) atTop (𝓝 α) →
      Tendsto (fun i => q (φ i)) atTop l)
    (H3 : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun i => (φ i:ℝ)*w (φ i)^3) atTop atTop →
      Tendsto (fun i => q (φ i)) atTop l) : Tendsto q atTop l := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨φ, hφ, hsφ⟩ := strictMono_subseq_of_tendsto_atTop hs
  let y : ℕ → ℝ := fun i => (s (φ i):ℝ)^(1/3:ℝ)*w (s (φ i))
  by_cases hb : ∃ b, ∃ᶠ i in atTop, y i ≤ b
  · obtain ⟨b, hb⟩ := hb
    have hfreq : ∃ᶠ i in atTop, y i ∈ Icc 0 b :=
      hb.mono fun i hi => ⟨mul_nonneg (by positivity) (hw _).le, hi⟩
    obtain ⟨α, hα, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq' hfreq
    refine ⟨φ ∘ ψ, ?_⟩
    rcases hα.1.eq_or_lt with h0 | h0
    · rw [← h0] at hlim
      exact H1 _ (hsφ.comp hψ) hlim
    · exact H2 _ (hsφ.comp hψ) α h0 hlim
  · push Not at hb
    have hbig : Tendsto y atTop atTop := tendsto_atTop.mpr fun b => by
      filter_upwards [hb b] with i hi using hi.le
    refine ⟨φ, H3 _ hsφ (((tendsto_pow_atTop three_ne_zero).comp hbig).congr fun i => ?_)⟩
    simp only [Function.comp, y, mul_pow]
    rw [← Real.rpow_natCast ((s (φ i):ℝ)^(1/3:ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num

/-- **The least loss is stable in the sample size.** -/
theorem same_hindsight (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hb : Close b)
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0))
    (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hτ2 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n)) :
    Tendsto (fun n => meanHindsight f (a n)/meanHindsight f (c n)) atTop (𝓝 1) :=
  regimes (q := fun n => meanHindsight f (a n)/meanHindsight f (c n)) hw
    (fun _ hφ hl => ScanCount.narrow_sizes h hne hb hw hd hτ hτ1 hc ha hφ hl)
    (fun _ hφ _ hα hl => middle_sizes h hne hb hw hw0 hτ hτ2 hc ha hφ hα hl)
    fun _ hφ hl => wide_sizes h hne hb hw hw0 hτ hτ2 hc ha hφ hl

/-- The least loss is of order at least n^(-2/3), in the form that is used. -/
theorem hind_rate (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0))
    (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) {g : ℕ → ℝ} (g0 : ∀ n, 0 ≤ g n)
    (hg : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*g n) atTop (𝓝 0)) :
    Tendsto (fun n => g n/meanHindsight f (c n)) atTop (𝓝 0) := by
  -- it is enough to have the bound along a subsequence
  have enough : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ m > 0, (∀ᶠ i in atTop, m ≤ (φ i:ℝ)^(2/3:ℝ)*meanHindsight f (c (φ i))) →
      Tendsto (fun i => g (φ i)/meanHindsight f (c (φ i))) atTop (𝓝 0) := fun φ hφ m hm hlow => by
    have hl : Tendsto (fun i => (φ i:ℝ)^(2/3:ℝ)*g (φ i)/m) atTop (𝓝 0) := by
      simpa using (hg.comp hφ.tendsto_atTop).div_const m
    refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (g0 _)
      (integral_nonneg fun X => Real.iInf_nonneg fun k => histLoss_nonneg _ _ _)) ?_ hl
    filter_upwards [hlow, hφ.tendsto_atTop.eventually_gt_atTop 0] with i h1 h2
    have h3 : (0:ℝ) < φ i := by exact_mod_cast h2
    have h4 : 0 < (φ i:ℝ)^(2/3:ℝ) := by positivity
    have h5 : 0 < meanHindsight f (c (φ i)) := (mul_pos_iff_of_pos_left h4).mp (hm.trans_le h1)
    rw [div_le_div_iff₀ h5 hm]
    have := mul_le_mul_of_nonneg_left h1 (g0 (φ i))
    linarith
  obtain ⟨C, a₀, w₀, hC, ha₀, hw₀, hctl⟩ := control h hne
  have big : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ m > 0, (∀ᶠ i in atTop, m ≤ (φ i:ℝ)^(1/3:ℝ)*w (φ i)) →
      Tendsto (fun i => g (φ i)/meanHindsight f (c (φ i))) atTop (𝓝 0) := fun φ hφ m hm hlow => by
    have ht := hφ.tendsto_atTop
    refine enough φ hφ (a₀*m^2) (by positivity) ?_
    filter_upwards [hlow, ht.eventually_ge_atTop 2, ht.eventually (hw0.eventually (gt_mem_nhds hw₀)),
      ht.eventually (hw0.eventually (gt_mem_nhds one_pos)), ht.eventually (hd.eventually_ge_atTop 2)]
      with i h1 h2 h3 h4 h5
    have h6 : (2:ℝ) ≤ φ i := by exact_mod_cast h2
    have h7 : 1/2 ≤ Real.log (φ i) :=
      (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2).trans (Real.log_le_log two_pos h6)
    rw [le_div_iff₀ (by linarith)] at h5
    have hpos := hw (φ i)
    obtain ⟨R, Z, H⟩ := hctl _ h2 _ hpos h3.le (by linarith)
    have hprob := sampleLaw_prob h.h1 (φ i)
    have g3 : a₀*w (φ i)^2 ≤ meanHindsight f (c (φ i)) := by
      have := integral_mono_ae (integrable_const (a₀*w (φ i)^2)) (ShortBins.hind_int h.h1 hpos h4.le (hc _))
        ((H.width_le h.h1 hpos hC ha₀ (hc _)).mono fun X hX => by
          obtain ⟨o, ho⟩ := hindsight_attained (f := f) (c := c (φ i)) hpos X ⟨1, le_rfl, by simpa using h4.le⟩
          have := hX o
          rw [← ho]
          rw [le_div_iff₀ ha₀] at this; linarith)
      simpa [meanHindsight] using this
    have e : (φ i:ℝ)^(2/3:ℝ) = ((φ i:ℝ)^(1/3:ℝ))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc a₀*m^2 ≤ a₀*((φ i:ℝ)^(1/3:ℝ)*w (φ i))^2 := by gcongr
      _ = (φ i:ℝ)^(2/3:ℝ)*(a₀*w (φ i)^2) := by rw [e]; ring
      _ ≤ _ := by gcongr
  refine regimes (q := fun n => g n/meanHindsight f (c n)) hw (fun φ hφ hl => ?_) (fun φ hφ α hα hl => ?_)
    fun φ hφ hl => ?_
  · obtain ⟨u, hD, hu⟩ := ScanCount.dense_extend hw hd hφ hl
    obtain ⟨m, hm, C, hall⟩ := ScanCount.dense_rule h hne hD
    obtain ⟨ε₁, hε₁, hn⟩ := hall 1 one_pos
    have ht := hφ.tendsto_atTop
    refine enough φ hφ m hm ?_
    filter_upwards [ht.eventually hn, ht.eventually (ScanCount.dd_sq hD),
      ht.eventually (hτ1.eventually (gt_mem_nhds hε₁))] with i h1 ⟨h2, _⟩ h3
    have h4 := (mul_le_mul_of_nonneg_right h2 (hτ _)).trans h3.le
    have h0 : 0 ≤ meanHindsight f (c (φ i)) :=
      integral_nonneg fun X => Real.iInf_nonneg fun k => histLoss_nonneg _ _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 h0)
    generalize ScanCount.dd u (φ i) = δ at h1 h4 ⊢
    rw [hu i] at h1
    exact (h1 _ _ (hc _) h4).1
  · exact big φ hφ (α/2) (half_pos hα) ((hl.eventually (lt_mem_nhds (half_lt_self hα))).mono fun i hi => hi.le)
  · refine big φ hφ 1 one_pos ?_
    filter_upwards [hl.eventually_ge_atTop 1] with i hi
    by_contra! hlt
    have h0 : 0 ≤ (φ i:ℝ)^(1/3:ℝ)*w (φ i) := mul_nonneg (by positivity) (hw _).le
    have h1 := pow_lt_one₀ h0 hlt three_ne_zero
    rw [mul_pow, ← Real.rpow_natCast ((φ i:ℝ)^(1/3:ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    norm_num at h1
    linarith

/-- The error of the selection is at most a multiple of log n / v. -/
theorem slack_le {F e x : ℝ} {n b v : ℕ} (hF : 0 < F) (he : 0 < e) (hx : 0 < x) (hx1 : x ≤ 1)
    (hn : 3 ≤ n) (hb : (n:ℝ)/2 ≤ b) (hl : 1 ≤ Real.log n) (hd : 1 ≤ n*x/Real.log n) :
    slack F e x b v ≤ 16*(F/e + 6*F + 18)*(Real.log n/v) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd := (one_le_div (by linarith)).mp hd
  have h1 : 1/x ≤ n := by rw [div_le_iff₀ hx]; linarith
  have h2 : Real.log (1/x) ≤ Real.log n := Real.log_le_log (by positivity) h1
  have h0 : 0 ≤ Real.log (1/x) := Real.log_nonneg ((one_le_div hx).mpr hx1)
  have h3 : Real.log (1/x+1) ≤ 2*Real.log n := by
    rw [← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by positivity) ?_
    have h4 : x⁻¹ ≤ n := by rwa [one_div] at h1
    norm_num; nlinarith
  have h4 : 3*(Real.log (1/x+1) + 1)/(b*x) ≤ 18 := by
    have h5 : Real.log n/2 ≤ b*x := by
      have := mul_le_mul_of_nonneg_right hb hx.le
      linarith
    rw [div_le_iff₀ (by linarith)]; linarith
  have h5 : 0 ≤ 3*(Real.log (1/x+1) + 1)/(b*x) := by
    have := Real.log_nonneg (show 1 ≤ 1/x+1 by linarith [one_div_pos.mpr hx])
    positivity
  have h6 : 0 ≤ F/e := by positivity
  unfold slack
  calc _ ≤ 16*Real.log n*(F/e + 6*F + 18)/v := by gcongr
    _ = _ := by ring

/-- **Hold-out matches hindsight.** Draw n observations independently from a positive nonconstant C¹
density f on [0,1]. Let the least width w tend to zero, with n w / log n → ∞. Split the sample into b
training and v validation observations, with b/n → 1 and v / (n^(2/3) log n) → ∞. For every k with
k w ≤ 1 fit k bins of width at least w to the training part, and to the full sample, with a training
score within τ of the least possible, where n^(2/3) τ → 0 and n w τ → 0. Let K minimise the
validation score of the training fits. Then the mean loss of the training fit with K bins, divided by the
mean of the least loss over k of the fits to the full sample, tends to one. -/
theorem hold_out (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0))
    (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hτ2 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0))
    {s : ∀ n, Fin (b n) ⊕ Fin (v n) → Fin n} (hs : ∀ n, Function.Injective (s n))
    (hb : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 1))
    (hv : Tendsto (fun n : ℕ => (v n:ℝ)/((n:ℝ)^(2/3:ℝ)*Real.log n)) atTop atTop)
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n))
    {K : ∀ n, (Fin n → ℝ) → Numbers (w n)} (hK : ∀ n, Rule (a n) (s n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (a n) (K n X) (train (s n) X) ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hv0 : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hv.eventually_gt_atTop 0] with n h1
    rcases Nat.eq_zero_or_pos (v n) with h0 | h0
    · simp [h0] at h1
    · exact h0
  have hC : Close b := by
    refine ⟨?_, hb⟩
    filter_upwards [hv0] with n h1
    have := Fintype.card_le_of_injective _ (hs n)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨F₀, hF₀⟩ := density_bound h.h1
  let F := max F₀ 1
  have hF : 0 < F := lt_max_of_lt_right one_pos
  have hr := same_hindsight h hne hC hw hw0 hd hτ hτ1 hτ2 hc ha
  have hg : Tendsto (fun n : ℕ => (Real.log n/v n)/meanHindsight f (c n)) atTop (𝓝 0) := by
    refine hind_rate h hne hw hw0 hd hτ hτ1 hc (g := fun n => Real.log n/v n)
      (fun n => div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)) ?_
    refine hv.inv_tendsto_atTop.congr fun n => ?_
    simp only [Pi.inv_apply, inv_div]; ring
  -- the two bounds at one sample size
  have key : ∀ e > 0, e < 1 → ∀ᶠ n in atTop, meanHindsight f (a n)/meanHindsight f (c n) ≤
      (∫ X, listLoss f (a n) (K n X) (train (s n) X) ∂sampleLaw f n)/meanHindsight f (c n) ∧
      (∫ X, listLoss f (a n) (K n X) (train (s n) X) ∂sampleLaw f n)/meanHindsight f (c n) ≤
        ((1+e)*(meanHindsight f (a n)/meanHindsight f (c n)) +
          16*(F/e + 6*F + 18)*((Real.log n/v n)/meanHindsight f (c n)))/(1-e) := fun e he he1 => by
    filter_upwards [hv0, hlog, hw0.eventually (gt_mem_nhds one_pos), hd.eventually_ge_atTop 1,
      eventually_ge_atTop 3, hb.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))] with n h1 h2 h3 h4 h5 h6
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [lt_div_iff₀ hn'] at h6
    have hb0 : 0 < b n := by
      have : (0:ℝ) < b n := by linarith
      exact_mod_cast this
    obtain ⟨-, s1, s2⟩ := selection h.h1 (F := F) (fun x => (hF₀ x).trans (le_max_left _ _)) hF (hw n) h3.le hb0 h1
      (ha n) (hs n) (hK n) he
    have s3 := slack_le (b := b n) (v := v n) hF he (hw n) h3.le h5 (by linarith) h2 h4
    have hH : 0 ≤ meanHindsight f (c n) :=
      integral_nonneg fun X => Real.iInf_nonneg fun k => histLoss_nonneg _ _ _
    refine ⟨div_le_div_of_nonneg_right s1 hH, ?_⟩
    rw [le_div_iff₀ (by linarith)]
    change (1-e)*_ ≤ (1+e)*meanHindsight f (a n) + _ at s2
    calc _ = (1-e)*(∫ X, listLoss f (a n) (K n X) (train (s n) X) ∂sampleLaw f n)/meanHindsight f (c n) := by ring
      _ ≤ ((1+e)*meanHindsight f (a n) + 16*(F/e + 6*F + 18)*(Real.log n/v n))/meanHindsight f (c n) :=
          div_le_div_of_nonneg_right (by linarith) hH
      _ = _ := by ring
  refine tendsto_order.mpr ⟨fun p hp => ?_, fun p hp => ?_⟩
  · filter_upwards [key (1/2) (by norm_num) (by norm_num), hr.eventually (lt_mem_nhds hp)] with n h1 h2
    exact h2.trans_le h1.1
  · have hq : Tendsto (fun e : ℝ => (1+e)/(1-e)) (𝓝[>] 0) (𝓝 1) := by
      have : ContinuousAt (fun e : ℝ => (1+e)/(1-e)) 0 := by fun_prop (disch := simp)
      have h1 := this.tendsto
      simp only [add_zero, sub_zero, div_one] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨h1, h2⟩, h3⟩ := (((hq.eventually (gt_mem_nhds hp)).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).and self_mem_nhdsWithin).exists
    have hl := ((hr.const_mul (1+e)).add (hg.const_mul (16*(F/e + 6*F + 18)))).div_const (1-e)
    rw [mul_one, mul_zero, add_zero] at hl
    filter_upwards [key e h3 h2, hl.eventually (gt_mem_nhds h1)] with n h4 h5
    exact h4.2.trans_lt h5

end OracleCount.HoldOut
