import ScanCount.Select
import ShortBins.Equal
import CountCurve.Main
import CountCurve.Exists
import Mathlib.Tactic

/-! # The perfect correction matches hindsight whenever n w / log n tends to infinity -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber CountCurve FrequencyRule
open Penalised.Extreme.Fast (Dense)

variable {f : ℝ → ℝ} {w τ : ℕ → ℝ} {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
  {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}

/-- **Widths far below n^(-1/3).** One statement for all fits and all choices. -/
theorem dense_rule (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hw : Dense w) :
    ∃ m > 0, ∃ C : ℝ, ∀ ε > 0, ∃ ε₁ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c → dd w n^2*τ ≤ ε₁ →
        m ≤ dd w n^2*meanHindsight f c ∧ dd w n^2*meanHindsight f c ≤ C ∧
        ∀ K : (Fin n → ℝ) → Numbers (w n), PerfectChoice f c K →
          |meanChoice f c K/meanHindsight f c - 1| ≤ ε := by
  obtain ⟨g, c₁, F, L, hr⟩ := exists_reg h hne
  obtain ⟨m, hm, C, hsel⟩ := select h.h1 hr hw
  refine ⟨m/2, by positivity, C, fun ε hε => ?_⟩
  obtain ⟨ε₁, hε₁, hn⟩ := hsel (min (m/4) (ε*m/4)) (lt_min (by positivity) (by positivity))
  have e1 := min_le_left (m/4) (ε*m/4)
  have e2 := min_le_right (m/4) (ε*m/4)
  refine ⟨ε₁, hε₁, ?_⟩
  filter_upwards [hn, (dd_top hw).eventually_gt_atTop 0, hw.positive, hw.scales.identity]
    with n ⟨s, s1, hs⟩ hd hw0 hid τ c hc hτ
  obtain ⟨a1, a2, a3⟩ := hs τ c hc hτ
  set d := dd w n
  change s - _ ≤ d^2*meanHindsight f c at a2
  change d^2*meanHindsight f c ≤ C at a3
  have h1 : m/2 ≤ d^2*meanHindsight f c := by linarith
  refine ⟨h1, a3, fun K hK => ?_⟩
  have b1 := a1 K hK
  have e3 : ∫ X, lo f d c (K X) X ∂sampleLaw f n = d^2*meanChoice f c K := by
    rw [meanChoice, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [lo, ShortBins.los]; field_simp
  rw [e3] at b1
  have hr : 0 < 1/d^2 := by positivity
  have hle : meanHindsight f c ≤ meanChoice f c K := by
    refine integral_mono (ShortBins.hind_int h.h1 hw0 hid.2.1 hc) ?_ fun X => hindsight_le X _
    have := ShortBins.choice_int h.h1 hw0 one_pos hc hK
    simpa only [ShortBins.los, div_one] using this
  have hd2 : 0 < d^2 := by positivity
  have hH : 0 < meanHindsight f c := by
    by_contra h0
    nlinarith [mul_nonneg hd2.le (neg_nonneg.mpr (not_lt.mp h0))]
  rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div hH).mpr hle)), sub_le_iff_le_add, div_le_iff₀ hH]
  refine le_of_mul_le_mul_left ?_ hd2
  have : ε*(m/2) ≤ ε*(d^2*meanHindsight f c) := by gcongr
  linarith

/-- The squared number of bins per unit is at most n^(2/3). -/
theorem dd_sq (hw : Dense w) : ∀ᶠ n : ℕ in atTop, dd w n^2 ≤ (n:ℝ)^(2/3:ℝ) ∧
    dd w n^2 = ((n:ℝ)/Extreme.Fast.gap w n)^(2/3:ℝ) := by
  filter_upwards [hw.gap_top.eventually_ge_atTop 1] with n hL
  have e : dd w n^2 = ((n:ℝ)/Extreme.Fast.gap w n)^(2/3:ℝ) := by
    unfold dd Extreme.Fast.countScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨?_, e⟩
  rw [e]
  exact Real.rpow_le_rpow (by positivity) (div_le_self (Nat.cast_nonneg _) hL) (by norm_num)

/-- The range of the widths. -/
theorem dense_of (hw : ∀ᶠ n in atTop, 0 < w n) (h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0))
    (h2 : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) : Dense w := by
  refine ⟨hw, ?_, h2⟩
  have h3 : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ)*w n)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h1, ?_⟩)
    filter_upwards [hw, eventually_gt_atTop 0] with n a b
    have : (0:ℝ) < n := by exact_mod_cast b
    exact mul_pos (Real.rpow_pos_of_pos this _) a
  refine ((Real.tendsto_log_atTop.comp h3).const_mul_atTop two_pos).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n b
  simp only [Function.comp, Extreme.Fast.gap]
  rw [Real.rpow_neg (Nat.cast_nonneg _), mul_inv]; rfl

theorem half_dense : Tendsto (fun n : ℕ => (n:ℝ)*(n:ℝ)^(-(1/2):ℝ)/Real.log n) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => x^(1/2:ℝ)/Real.log x) atTop atTop := by
    have h2 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => (Real.log x/x^(1/2:ℝ))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h2, ?_⟩)
      filter_upwards [eventually_gt_atTop 1] with x hx
      have := Real.log_pos hx
      exact div_pos this (Real.rpow_pos_of_pos (by linarith) _)
    exact h3.congr fun x => by rw [inv_div]
  refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  congr 1
  nth_rewrite 2 [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_add hn']; norm_num

/-- Widths with n^(1/3) w → 0 along a subsequence agree there with widths that are far below n^(-1/3)
along all n. -/
theorem dense_extend (hw : ∀ n, 0 < w n) (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (fun i => (φ i:ℝ)^(1/3:ℝ)*w (φ i)) atTop (𝓝 0)) :
    ∃ v, Dense v ∧ ∀ i, v (φ i) = w (φ i) := by
  classical
  let v : ℕ → ℝ := fun n => if n ∈ range φ then w n else (n:ℝ)^(-(1/2):ℝ)
  have hv1 : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [v]; split_ifs
    · exact hw n
    · positivity
  have hv2 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*v n) atTop (𝓝 0) := by
    have h6 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(-(1/2):ℝ)) atTop (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/6 by norm_num)).comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      simp only [Function.comp]
      rw [← Real.rpow_add hn']; norm_num
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hlim ε hε
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp h6 ε hε
    refine ⟨max (φ I) J, fun n hn => ?_⟩
    by_cases hr : n ∈ range φ
    · obtain ⟨i, rfl⟩ := hr
      simp only [v, mem_range_self, ite_true]
      exact hI i (hφ.le_iff_le.mp ((le_max_left _ _).trans hn))
    · simp only [v, hr, ite_false]
      exact hJ n ((le_max_right _ _).trans hn)
  have hv3 : Tendsto (fun n : ℕ => n*v n/Real.log n) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hd.eventually_ge_atTop b, half_dense.eventually_ge_atTop b] with n h1 h2
    simp only [v]; split_ifs
    · exact h1
    · exact h2
  exact ⟨v, dense_of hv1 hv2 hv3, fun i => by simp [v]⟩

/-- Along a sequence of sample sizes with n^(1/3) w → 0. -/
theorem dense_along (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hw : ∀ n, 0 < w n) (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (hK : ∀ n, PerfectChoice f (c n) (K n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun i => (φ i:ℝ)^(1/3:ℝ)*w (φ i)) atTop (𝓝 0)) :
    Tendsto (fun i => meanChoice f (c (φ i)) (K (φ i))/meanHindsight f (c (φ i))) atTop (𝓝 1) := by
  have ht := hφ.tendsto_atTop
  obtain ⟨v, hD, hv⟩ := dense_extend hw hd hφ hlim
  obtain ⟨m, hm, C, hall⟩ := dense_rule h hne hD
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨ε₁, hε₁, hn⟩ := hall (ε/2) (half_pos hε)
  refine eventually_atTop.mp ?_
  filter_upwards [ht.eventually hn, ht.eventually (dd_sq hD), ht.eventually (hτ0.eventually (gt_mem_nhds hε₁))]
    with i h1 ⟨h2, _⟩ h3
  have e := hv i
  have h4 : dd v (φ i)^2*τ (φ i) ≤ ε₁ := (mul_le_mul_of_nonneg_right h2 (hτ _)).trans h3.le
  generalize dd v (φ i) = δ at h1 h4
  rw [e] at h1
  have := (h1 _ _ (hc _) h4).2.2 _ (hK _)
  rw [Real.dist_eq]; linarith

/-- **The perfect correction matches hindsight at every least width far above log n / n.** Draw n
observations independently from a positive nonconstant C¹ density f on [0,1]. Let the least width w
tend to zero, with n w / log n → ∞. For every k with k w ≤ 1 fit k bins of width at least w, with a
training score within τ ≥ 0 of the least possible, where n^(2/3) τ → 0 and n w τ → 0. Let K minimise
the training score plus its exact mean gap to the test score. Then the mean loss at K, divided by the
mean of the least loss over k, tends to one. -/
theorem perfect_dense (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0))
    (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hτ2 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (hK : ∀ n, PerfectChoice f (c n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨φ, hφ, hsφ⟩ := strictMono_subseq_of_tendsto_atTop hs
  let y : ℕ → ℝ := fun i => (s (φ i):ℝ)^(1/3:ℝ)*w (s (φ i))
  have ht := hsφ.tendsto_atTop
  by_cases hb : ∃ b, ∃ᶠ i in atTop, y i ≤ b
  · obtain ⟨b, hb⟩ := hb
    have hfreq : ∃ᶠ i in atTop, y i ∈ Icc 0 b :=
      hb.mono fun i hi => ⟨mul_nonneg (by positivity) (hw _).le, hi⟩
    obtain ⟨a, ha, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq' hfreq
    refine ⟨φ ∘ ψ, ?_⟩
    rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0] at hlim
      exact dense_along h hne hw hd hτ hτ1 hc hK (hsφ.comp hψ) hlim
    · exact ratio_along h hne hw hw0 hτ hτ2 hc hK (hsφ.comp hψ) h0 hlim
  · push Not at hb
    have hbig : Tendsto y atTop atTop := tendsto_atTop.mpr fun b => by
      have := hb b
      filter_upwards [this] with i hi using hi.le
    refine ⟨φ, ratio_wide h hne (N := s ∘ φ) (w := w ∘ s ∘ φ) (τ := τ ∘ s ∘ φ) (fun i => hw _)
      (hw0.comp ht) (fun i => hτ _) (hτ2.comp ht) ?_ (fun i => hc _) (fun i => hK _)⟩
    refine ((tendsto_pow_atTop three_ne_zero).comp hbig).congr fun i => ?_
    simp only [Function.comp, y, mul_pow]
    rw [← Real.rpow_natCast ((s (φ i):ℝ)^(1/3:ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num

/-- **Equal bins beat hindsight over the number of fitted bins.** Let f and the fits be as above, now
with n^(1/3) w → 0. Put L = 2 log(n^(-1/3)/w). Then the mean of the least loss over k lies between two
positive multiples of (L/n)^(2/3), so it tends to zero, and the mean loss of ⌊n^(1/3)⌋ equal bins
divided by it tends to zero. -/
theorem equal_dense (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0))
    (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) :
    (∃ m > 0, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      m*(2*Real.log ((n:ℝ)^(-(1/3):ℝ)/w n)/n)^(2/3:ℝ) ≤ ∫ X, hindsight f (c n) X ∂sampleLaw f n ∧
      ∫ X, hindsight f (c n) X ∂sampleLaw f n ≤ C*(2*Real.log ((n:ℝ)^(-(1/3):ℝ)/w n)/n)^(2/3:ℝ)) ∧
    Tendsto (fun n => ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (∫ X, histLoss f X (cutBins (evenCuts ⌊(n:ℝ)^(1/3:ℝ)⌋₊)) ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 0) := by
  have hD := dense_of (Eventually.of_forall hw) hw0 hd
  obtain ⟨m, hm, C, hall⟩ := dense_rule h hne hD
  obtain ⟨ε₁, hε₁, hn⟩ := hall 1 one_pos
  have hτ' : ∀ᶠ n in atTop, dd w n^2*τ n ≤ ε₁ := by
    filter_upwards [dd_sq hD, hτ1.eventually (gt_mem_nhds hε₁)] with n ⟨h2, _⟩ h3
    exact (mul_le_mul_of_nonneg_right h2 (hτ _)).trans h3.le
  have hbd : ∀ᶠ n in atTop, m ≤ dd w n^2*meanHindsight f (c n) ∧ dd w n^2*meanHindsight f (c n) ≤ C := by
    filter_upwards [hn, hτ'] with n h1 h2
    exact ⟨(h1 _ _ (hc n) h2).1, (h1 _ _ (hc n) h2).2.1⟩
  have hdt := dd_top hD
  refine ⟨⟨m, hm, C, ?_⟩, ?_, ?_⟩
  · filter_upwards [hbd, dd_sq hD, hdt.eventually_gt_atTop 0, hD.gap_top.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with n ⟨h1, h2⟩ ⟨_, h3⟩ h4 h5 h6
    have hn' : (0:ℝ) < n := by exact_mod_cast h6
    change m*(Extreme.Fast.gap w n/n)^(2/3:ℝ) ≤ meanHindsight f (c n) ∧
      meanHindsight f (c n) ≤ C*(Extreme.Fast.gap w n/n)^(2/3:ℝ)
    have e : (Extreme.Fast.gap w n/n)^(2/3:ℝ) = (dd w n^2)⁻¹ := by
      rw [h3, ← Real.inv_rpow (by positivity), inv_div]
    have hd2 : 0 < dd w n^2 := by positivity
    rw [e]
    constructor
    · rw [← div_eq_mul_inv, div_le_iff₀ hd2]; linarith
    · rw [← div_eq_mul_inv, le_div_iff₀ hd2]; linarith
  · have hlim : Tendsto (fun n => C*(dd w n^2)⁻¹) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop two_ne_zero).comp hdt).inv_tendsto_atTop.const_mul C
      rwa [mul_zero] at this
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hbd, hdt.eventually_gt_atTop 0] with n ⟨h1, _⟩ h4
      have hd2 : 0 < dd w n^2 := by positivity
      exact ((mul_pos_iff_of_pos_left hd2).mp (hm.trans_le h1)).le
    · filter_upwards [hbd, hdt.eventually_gt_atTop 0] with n ⟨_, h1⟩ h4
      have hd2 : 0 < dd w n^2 := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hd2]
      change meanHindsight f (c n)*_ ≤ C
      linarith
  · obtain ⟨A, hA, hrate⟩ := ShortBins.even_rate h.h1
    have hlim : Tendsto (fun n => A/m*(Extreme.Fast.gap w n)^(-(2/3):ℝ)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp hD.gap_top).const_mul (A/m)
      rwa [mul_zero] at this
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hbd, hdt.eventually_gt_atTop 0] with n ⟨h1, _⟩ h4
      have hd2 : 0 < dd w n^2 := by positivity
      exact div_nonneg (integral_nonneg fun X => histLoss_nonneg _ _ _)
        ((mul_pos_iff_of_pos_left hd2).mp (hm.trans_le h1)).le
    · filter_upwards [hbd, hdt.eventually_gt_atTop 0, hrate, dd_sq hD, hD.gap_top.eventually_gt_atTop 0,
        eventually_gt_atTop 0] with n ⟨h1, _⟩ h4 h5 ⟨_, h6⟩ h7 h8
      have hn' : (0:ℝ) < n := by exact_mod_cast h8
      have hd2 : 0 < dd w n^2 := by positivity
      have hH : 0 < meanHindsight f (c n) := (mul_pos_iff_of_pos_left hd2).mp (hm.trans_le h1)
      change _/meanHindsight f (c n) ≤ _
      rw [div_le_iff₀ hH]
      refine h5.trans ?_
      have e : (n:ℝ)^(-(2/3):ℝ) = (Extreme.Fast.gap w n)^(-(2/3):ℝ)*(dd w n^2)⁻¹ := by
        rw [h6, Real.div_rpow hn'.le h7.le, inv_div, Real.rpow_neg hn'.le, Real.rpow_neg h7.le]
        field_simp
      rw [e]
      have h9 : (dd w n^2)⁻¹ ≤ meanHindsight f (c n)/m := by
        rw [le_div_iff₀ hm, inv_mul_le_iff₀ hd2]; exact h1
      calc _ ≤ A*((Extreme.Fast.gap w n)^(-(2/3):ℝ)*(meanHindsight f (c n)/m)) := by gcongr
        _ = _ := by ring

end OracleCount.ScanCount
