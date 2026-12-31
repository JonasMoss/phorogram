import CountCurve.Cells
import FactorFour.Main

/-! # Loss and gap of every near-best histogram, with one random variable Z -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

/-- The gap between test and training score. -/
def gapOf (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) : ℝ :=
  histLoss f X B - (∫ x in (0:ℝ)..1, f x^2) - score X B

private theorem massErr_meas {f : ℝ → ℝ} {n : ℕ} (l r : ℝ) :
    Measurable fun X : Fin n → ℝ => massErr f X l r := (measurable_sampleMass n l r).sub_const _

/-- What holds for almost every sample, for all numbers of bins at once. -/
structure Control (f : ℝ → ℝ) (n : ℕ) (w C a : ℝ) (R Z : (Fin n → ℝ) → ℝ) : Prop where
  ref_meas : Measurable R
  ref_int : Integrable R (sampleLaw f n)
  meas : Measurable Z
  nonneg : ∀ X, 0 ≤ Z X
  int : Integrable (fun X => Z X ^ 2) (sampleLaw f n)
  mean : ∫ X, Z X ^ 2 ∂sampleLaw f n ≤ C/(n*w)^2
  all : ∀ᵐ X ∂sampleLaw f n, ∀ (k : ℕ) (c : Fin (k+1) → ℝ) (τ : ℝ), 1 ≤ k → k*w ≤ 1 →
    NearBest w τ X c → (gapOf f X (cutBins c)/2 - R X)^2 ≤
      Z X * (C*histLoss f X (cutBins c) + C*w^2) ∧
    a/k^2 ≤ histLoss f X (cutBins c) ∧ histLoss f X (cutBins c) ≤ C*(τ + Z X + 1/k^2)
  /-- Any k bins have a loss of at least a/k². -/
  low : ∀ (X : Fin n → ℝ) (k : ℕ) (c : Fin (k+1) → ℝ), BinNumber.Cuts c → a/k^2 ≤ histLoss f X (cutBins c)
  /-- The noise in the mean of any step function g, also one that comes from other data. -/
  other : ∀ᵐ X ∂sampleLaw f n, ∀ (k : ℕ) (c : Fin (k+1) → ℝ) (g : Fin k → ℝ), WideCuts w c →
    (∑ i, g i * massErr f X (c i.castSucc) (c i.succ) - R X)^2 ≤ Z X * (C*stepLoss f c g + C*w^2)

/-- A density with a continuous derivative that is not constant moves on some interval. -/
theorem exists_moves {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ A B s, Moves (ext f) A B s := by
  have hc := h.smooth
  have hd : DifferentiableOn ℝ f (Icc 0 1) := hc.differentiableOn (by norm_num)
  have hc' : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Ioo (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0 := by
    by_contra! hno
    have h1 : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 := by
      refine constant_of_derivWithin_zero hd fun x hx => ?_
      rcases hx.1.eq_or_lt with e | e
      · have h2 : x ∈ closure (Ioo (0:ℝ) 1) := by
          rw [closure_Ioo zero_ne_one]; exact ⟨hx.1,hx.2.le⟩
        have h3 := (hc'.continuousWithinAt ⟨hx.1,hx.2.le⟩).mono Ioo_subset_Icc_self
        have h4 := h3.mem_closure_image h2
        have h5 : derivWithin f (Icc 0 1) '' Ioo 0 1 ⊆ {0} := by
          rintro _ ⟨y,hy,rfl⟩; exact hno y hy
        simpa using closure_mono h5 h4
      · exact hno x ⟨e,hx.2⟩
    have h2 := h.mass
    rw [intervalIntegral.integral_congr (g := fun _ => f 0) fun x hx => h1 x (by
      rwa [uIcc_of_le zero_le_one] at hx)] at h2
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h2
    obtain ⟨x, hx, hx'⟩ := hne
    exact hx' ((h1 x hx).trans h2)
  set s := |derivWithin f (Icc 0 1) x| / 2 with hs
  have hs0 : 0 < s := by have := abs_pos.mpr hx0; positivity
  -- the derivative is within s of its value at x near x
  have hnear := Metric.continuousWithinAt_iff.mp (hc'.continuousWithinAt (Ioo_subset_Icc_self hx))
    s hs0
  obtain ⟨δ, hδ, hball⟩ := hnear
  let ρ := min (δ/2) (min (x/2) ((1-x)/2))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have r1 : ρ ≤ δ/2 := min_le_left _ _
  have r2 : ρ ≤ x/2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : ρ ≤ (1-x)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ∀ y ∈ Icc (x-ρ) (x+ρ), y ∈ Ioo (0:ℝ) 1 ∧ dist y x < δ := fun y hy => by
    refine ⟨⟨by linarith [hy.1,hx.1],by linarith [hy.2,hx.2]⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1,hy.2]
  refine ⟨x-ρ, x+ρ, s, by linarith [hx.1], by linarith, by linarith [hx.2], hs0, ?_⟩
  suffices main : ∀ u ∈ Icc (x-ρ) (x+ρ), ∀ v ∈ Icc (x-ρ) (x+ρ), u < v →
      s*|u-v| ≤ |ext f u - ext f v| by
    intro u hu v hv
    rcases lt_trichotomy u v with e | rfl | e
    · exact main u hu v hv e
    · simp
    · rw [abs_sub_comm u, abs_sub_comm (ext f u)]; exact main v hv u hu e
  intro u hu v hv huv
  have hI : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc (hsub u hu).1.1.le (hsub v hv).1.2.le
  obtain ⟨y, hy, hyd⟩ := exists_hasDerivAt_eq_slope f (derivWithin f (Icc 0 1)) huv
    (hd.continuousOn.mono hI) fun y hy => by
      have hy' : Icc (0:ℝ) 1 ∈ nhds y := Icc_mem_nhds ((hsub u hu).1.1.trans hy.1)
        (hy.2.trans (hsub v hv).1.2)
      exact ((hd y (hI (Ioo_subset_Icc_self hy))).hasDerivWithinAt).hasDerivAt hy'
  have hy2 := hsub y ⟨hu.1.trans hy.1.le, hy.2.le.trans hv.2⟩
  have hdy := hball (Ioo_subset_Icc_self hy2.1) hy2.2
  rw [Real.dist_eq] at hdy
  have h6 : s ≤ |derivWithin f (Icc 0 1) y| := by
    have := abs_sub_abs_le_abs_sub (derivWithin f (Icc 0 1) x) (derivWithin f (Icc 0 1) y)
    rw [abs_sub_comm] at this
    have e : |derivWithin f (Icc 0 1) x| = 2*s := by rw [hs]; ring
    linarith
  rw [ext_eq (Ioo_subset_Icc_self (hsub u hu).1), ext_eq (Ioo_subset_Icc_self (hsub v hv).1),
    abs_sub_comm u, abs_sub_comm (f u), abs_of_pos (sub_pos.mpr huv)]
  rw [hyd, abs_div, abs_of_pos (sub_pos.mpr huv), le_div_iff₀ (sub_pos.mpr huv)] at h6
  exact h6

/-- The slope bound, for all real arguments of the extension. -/
theorem exists_lip {f : ℝ → ℝ} (h : FactorFour.Density f) :
    ∃ L, 0 ≤ L ∧ ∀ x y, |ext f x - ext f y| ≤ L*|x-y| := by
  obtain ⟨K,hK⟩ := h.smooth.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 1) isCompact_Icc
  refine ⟨K, K.2, fun x y => ?_⟩
  have h1 := hK.dist_le_mul _ (clip_mem x) _ (clip_mem y)
  rw [Real.dist_eq, Real.dist_eq] at h1
  refine (show |ext f x - ext f y| ≤ _ from h1).trans (mul_le_mul_of_nonneg_left ?_ K.2)
  have h2 := abs_max_sub_max_le_max (0:ℝ) (min x 1) 0 (min y 1)
  have h3 := abs_min_sub_min_le_max x 1 y 1
  rw [sub_self, abs_zero] at h2 h3
  rw [max_eq_right (abs_nonneg (min x 1 - min y 1))] at h2
  rw [max_eq_left (abs_nonneg (x-y))] at h3
  exact h2.trans h3

theorem gapOf_ext {f : ℝ → ℝ} {n : ℕ} (X : Fin n → ℝ) (B : Bins) :
    gapOf (ext f) X B = gapOf f X B := by
  unfold gapOf
  rw [GeneralPilot.histLoss_ext]
  congr 2
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [ext_eq hx]

theorem stepLoss_ext {f : ℝ → ℝ} {k : ℕ} {c : Fin (k+1) → ℝ} (hc : BinNumber.Cuts c) (g : Fin k → ℝ) :
    stepLoss (ext f) c g = stepLoss f c g := by
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (hc.lt i).le] at hx
  simp only [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨(hc.mem _).1.trans hx.1, hx.2.trans (hc.mem _).2⟩)]

theorem prim_ext {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : prim (ext f) x = prim f x := by
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hx.1] at hy
  exact ext_eq ⟨hy.1, hy.2.trans hx.2⟩

theorem massErr_ext {f : ℝ → ℝ} {k n : ℕ} {c : Fin (k+1) → ℝ} (hc : BinNumber.Cuts c)
    (X : Fin n → ℝ) (i : Fin k) :
    massErr (ext f) X (c i.castSucc) (c i.succ) = massErr f X (c i.castSucc) (c i.succ) := by
  rw [massErr, massErr, prim_ext (hc.mem _), prim_ext (hc.mem _)]

/-- **Loss and gap of all near-best histograms**, for every sample size and least width with
n w ≥ 1. -/
theorem control {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ C a w₀ : ℝ, 0 < C ∧ 0 < a ∧ 0 < w₀ ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (w : ℝ), 0 < w → w ≤ w₀ → 1 ≤ n*w →
      ∃ R Z, Control f n w C a R Z := by
  have H := h.h1
  obtain ⟨A, B, s, hs⟩ := exists_moves h hne
  obtain ⟨L, hL0, hL⟩ := exists_lip h
  obtain ⟨D, hD, w₀, hw₀, hcell⟩ := cells H.dens
  have hf := H.dens.cont
  have hlen := sub_pos.mpr hs.lt
  have hs0 := hs.pos
  refine ⟨D + 36 + 1152*L^2 + 576 + 136*L^2 + 2, s^2*(B-A)^3/16, min w₀ (1/2), by positivity,
    by positivity, by positivity, ?_⟩
  intro n hn w hw hww hnw
  obtain ⟨hw1, hw2⟩ := le_min_iff.mp hww
  have hprob := sampleLaw_prob H n
  let m := ⌊1/w⌋₊
  have hfl : (m:ℝ) ≤ 1/w := Nat.floor_le (by positivity)
  have hfu : 1/w < m+1 := Nat.lt_floor_add_one _
  have h2w : 2 ≤ 1/w := by rw [le_div_iff₀ hw]; linarith
  have hm0 : (0:ℝ) < m := by linarith
  have r1 : w ≤ 1/m := by
    rw [le_div_iff₀ hm0]; rw [le_div_iff₀ hw] at hfl; linarith
  have r2 : 1/(m:ℝ) ≤ 2*w := by
    rw [div_le_iff₀ hm0]
    have : 1/(2*w) ≤ m := by
      have e : 1/(2*w) = 1/w/2 := by field_simp
      rw [e]; linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hmr : (m:ℝ)*(1/m) = 1 := by field_simp
  obtain ⟨Z, hZm, hZ0, hZi, hZe, hZa⟩ := hcell n hn w hw hw1 hnw m (1/m) r1 r2 hmr
  rw [H.law_ext] at hZi hZe hZa
  have hn0 : 0 < n := by omega
  refine ⟨common (ext f) m (1/m), Z, ?_, ?_, hZm, hZ0, hZi, hZe.trans ?_, ?_, fun X k c hC => ?_, ?_⟩
  · exact Finset.measurable_sum _ fun j _ => (massErr_meas _ _).const_mul _
  · refine integrable_finsetSum _ fun j hj => Integrable.const_mul ?_ _
    have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    have hr : (0:ℝ) < 1/m := by positivity
    have q1 : ((j:ℝ)+1)*(1/m) ≤ 1 := (mul_le_mul_of_nonneg_right hj' hr.le).trans_eq hmr
    have := (H.dens.mass_var hn0 (l := (j:ℝ)*(1/m)) (r := ((j:ℝ)+1)*(1/m)) (by positivity)
      (by nlinarith) q1).1
    rw [H.law_ext] at this
    exact ((memLp_two_iff_integrable_sq (massErr_meas _ _).aestronglyMeasurable).mpr
      this).integrable one_le_two
  · gcongr; linarith [sq_nonneg L]
  · filter_upwards [hZa] with X ⟨M, hM, hMZ⟩ k c τ hk hkw hc
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hC := hc.wide.cuts hw
    have e1 := excess_sq hw r1 r2 hmr hc.wide hf hL0 hL hM
    have e2 := loss_lower hf hs hC X
    have e3 := near_le hw r1 r2 hmr hk hkw hc hf hL0 hL hM
    rw [hMZ] at e1 e3
    rw [excess, ← gapOf, gapOf_ext] at e1
    rw [GeneralPilot.histLoss_ext] at e1 e2 e3
    have l0 := histLoss_nonneg f X (cutBins c)
    have z0 := hZ0 X
    refine ⟨e1.trans (mul_le_mul_of_nonneg_left ?_ z0), e2, e3.trans ?_⟩
    · nlinarith [sq_nonneg L, sq_nonneg w, mul_nonneg (sq_nonneg L) l0,
        mul_nonneg (sq_nonneg L) (sq_nonneg w), mul_nonneg hD.le l0, mul_nonneg hD.le (sq_nonneg w)]
    · have t0 : 0 ≤ τ := by linarith [hc.best c hc.wide]
      have hL2 := sq_nonneg L
      have k0 : 0 ≤ 1/(k:ℝ)^2 := by positivity
      rw [show 136*L^2/(k:ℝ)^2 = 136*L^2*(1/k^2) by ring]
      nlinarith [mul_nonneg hL2 t0, mul_nonneg hL2 z0, mul_nonneg hL2 k0, mul_nonneg hD.le t0,
        mul_nonneg hD.le z0, mul_nonneg hD.le k0]
  · have e2 := loss_lower hf hs hC X
    rw [GeneralPilot.histLoss_ext] at e2
    exact e2
  · filter_upwards [hZa] with X ⟨M, hM, hMZ⟩ k c g hc
    have hC := hc.cuts hw
    have e1 := heights_sq hw r1 r2 hmr hc hf hL0 hL hM g
    rw [hMZ, stepLoss_ext hC] at e1
    simp only [massErr_ext hC] at e1
    refine e1.trans (mul_le_mul_of_nonneg_left ?_ (hZ0 X))
    have l0 : 0 ≤ stepLoss f c g := stepLoss_nonneg hC
    nlinarith [sq_nonneg L, sq_nonneg w, mul_nonneg (sq_nonneg L) l0,
      mul_nonneg (sq_nonneg L) (sq_nonneg w), mul_nonneg hD.le l0, mul_nonneg hD.le (sq_nonneg w)]

end OracleCount.CountCurve
