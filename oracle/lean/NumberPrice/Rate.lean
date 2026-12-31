import NumberPrice.Number
import BestWidth.PriceSlope

/-! # The number of bins at a price

The curve is concave in the price. Its slope μ at a price p is the limit of k w for the best fit at price
p, and p is a price for μ. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

section
variable {θ F : ℝ → ℝ} {m M Θ p μ : ℝ} (P : Profile θ F m M Θ)
include P

theorem curve_concave : ConcaveOn ℝ univ fun s => curve θ F s 0 := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have := curve_conc P x y (a := 0) (b := 0) (by norm_num) (by norm_num) hs ht hst
  simpa only [smul_eq_mul, mul_zero, add_zero] using this

/-- If the curve has slope μ at p, then p is a price for μ. -/
theorem slope_price (h : HasDerivAt (fun s => curve θ F s 0) μ p) : IsPrice θ F μ p := by
  intro s
  have hc := curve_concave P
  rcases lt_trichotomy s p with hs | hs | hs
  · have := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hs h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst hs; exact le_rfl
  · have := hc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) hs h
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

theorem slope_le_one (h : HasDerivAt (fun s => curve θ F s 0) μ p) : μ ≤ 1 := by
  have h1 := slope_price P h (p-1)
  have h2 := P.curve_price (q := 0) p (p-1) (by norm_num)
  norm_num at h2
  linarith

/-- **At every price except zero the curve has a slope**: the mean number of bins of the exact fits, at
the prices p/F, over the interval. -/
theorem price_slope (hp : p ≠ 0) : HasDerivAt (fun s => curve θ F s 0)
    (∫ y in (0:ℝ)..1, BestWidth.countRate (θ y) (p/F y)) p := by
  have hd : ∀ y, HasDerivAt (fun s => F y * H (θ y) (s/F y) 0) (BestWidth.countRate (θ y) (p/F y)) p :=
    fun y => by
      have hF := P.F_pos y
      have h1 := ((BestWidth.H_price_deriv (θ y) (div_ne_zero hp hF.ne')).comp p
        ((hasDerivAt_id p).div_const (F y))).const_mul (F y)
      refine h1.congr_deriv ?_
      field_simp
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume) (a := 0) (b := 1)
    (F := fun s y => F y * H (θ y) (s/F y) 0) (x₀ := p) (s := univ)
    (F' := fun y => BestWidth.countRate (θ y) (p/F y)) (bound := fun _ => 1)
    univ_mem ?_ (P.H_int p h0) ?_ ?_ intervalIntegrable_const ?_
  · exact key.2
  · exact Eventually.of_forall fun s => (P.H_meas s h0).aestronglyMeasurable
  · have hu : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine Measurable.aestronglyMeasurable (measurable_of_tendsto_metrizable (f := fun (n:ℕ) y =>
      (1/((n:ℝ)+2))⁻¹*(F y * H (θ y) ((p+1/((n:ℝ)+2))/F y) 0 - F y * H (θ y) (p/F y) 0))
      (fun n => ((P.H_meas _ h0).sub (P.H_meas p h0)).const_mul _) ?_)
    refine tendsto_pi_nhds.mpr fun y => ?_
    simpa only [Function.comp_def, smul_eq_mul] using (hd y).tendsto_slope_zero_right.comp hu
  · refine ae_of_all _ fun y _ => LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
    have hF := P.F_pos y
    have k (a b : ℝ) : F y*H (θ y) (a/F y) 0 ≤ F y*H (θ y) (b/F y) 0 + |a-b| := by
      have h1 := mul_le_mul_of_nonneg_left (H_price_le (θ y) (a/F y) (b/F y) h0) hF.le
      rw [← sub_div, abs_div, abs_of_pos hF, mul_add, mul_div_cancel₀ _ hF.ne'] at h1
      exact h1
    have k1 := k s t
    have k2 := k t s
    rw [abs_sub_comm] at k2
    simp only [Real.dist_eq, Real.coe_nnabs, abs_one, one_mul]
    rw [abs_le]; constructor <;> linarith
  · exact ae_of_all _ fun y _ => hd y

/-- The loss at a price is at most a chord of the curve in the weight of the loss. -/
theorem lossAt_chord (s : ℝ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/2) :
    q*lossAt θ F s ≤ curve θ F s 0 - curve θ F s (-q) := by
  have hc : ConcaveOn ℝ (Icc (-(1/2):ℝ) (1/2)) fun q => curve θ F s q := by
    refine ⟨convex_Icc _ _, fun a ha b hb u v hu hv huv => ?_⟩
    have := curve_conc P s s (abs_le.mpr ha) (abs_le.mpr hb) hu hv huv
    rw [show u*s + v*s = s by rw [← add_mul, huv, one_mul]] at this
    simpa only [smul_eq_mul] using this
  have := hc.le_slope_of_hasDerivAt (x := -q) (y := 0) (by constructor <;> linarith)
    (by constructor <;> norm_num) (by linarith) (curve_deriv P s)
  rw [slope_def_field, le_div_iff₀ (by linarith)] at this
  linarith

theorem lossAt_le (s : ℝ) : lossAt θ F s ≤ 2*(curve θ F s 0 - curve θ F s (-(1/2))) := by
  linarith [lossAt_chord P s (q := 1/2) (by norm_num) le_rfl]

/-- If the curve does not grow with the price, then the losses at all prices are bounded. -/
theorem loss_bounded (hμ : μ ≤ 0) (h : IsPrice θ F μ p) : ∃ B, 0 ≤ B ∧ ∀ s, lossAt θ F s ≤ B := by
  have h2 : |(-(1/2):ℝ)| ≤ 1/2 := by rw [abs_neg, abs_of_pos]; norm_num
  let I := ∫ y in (0:ℝ)..1, F y*(-(1800*V))
  let B₁ := 2*(curve θ F p 0 + |p| - I)
  let B₂ := 2*(flat θ F 0 - curve θ F 0 (-(1/2)))
  refine ⟨|B₁| + |B₂|, by positivity, fun s => (lossAt_le P s).trans ?_⟩
  rcases le_or_gt 0 s with hs | hs
  · have a1 : curve θ F s 0 ≤ curve θ F p 0 + |p| := by
      rcases le_total p s with hps | hps
      · have := h s
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hps) hμ
        linarith [abs_nonneg p]
      · have := P.curve_price (q := 0) s p (by norm_num)
        rw [abs_of_nonpos (by linarith)] at this
        linarith [le_abs_self p]
    have a2 : I ≤ curve θ F s (-(1/2)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((P.height_cont.mul continuous_const).intervalIntegrable _ _) (P.H_int s h2) fun y _ => ?_
      exact mul_le_mul_of_nonneg_left (H_bounds _ (div_nonneg hs (P.F_pos y).le) h2).1 (P.F_pos y).le
    have : 2*(curve θ F s 0 - curve θ F s (-(1/2))) ≤ B₁ := by simp only [B₁]; linarith
    linarith [le_abs_self B₁, abs_nonneg B₂]
  · have a1 := P.curve_sub_le s
    have a2 := P.curve_price (q := -(1/2)) 0 s h2
    rw [abs_of_pos (by linarith)] at a2
    have : 2*(curve θ F s 0 - curve θ F s (-(1/2))) ≤ B₂ := by simp only [B₂]; linarith
    linarith [le_abs_self B₂, abs_nonneg B₁]

end

variable {f : ℝ → ℝ}

theorem cube_width (c : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(c*(n:ℝ)^(-(1/3):ℝ))) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_neg hn'.le]; field_simp

/-- There is a number of bins with k w just below z. -/
theorem number_near {w z : ℝ} (hw : 0 < w) (hwz : w ≤ z) (hz : z ≤ 1) :
    ∃ k : Numbers w, k*w ≤ z ∧ z - w < k*w := by
  have h1 := Nat.floor_le (show 0 ≤ z/w by have := hw.trans_le hwz; positivity)
  have h2 := Nat.lt_floor_add_one (z/w)
  rw [le_div_iff₀ hw] at h1
  rw [div_lt_iff₀ hw] at h2
  exact ⟨⟨⌊z/w⌋₊, Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hw]; linarith), h1.trans hz⟩, h1,
    by change _ < (⌊z/w⌋₊:ℝ)*w; linarith⟩

/-- **Few bins have a large loss**, at least of order 1/z² for k w near z. -/
theorem loss_low (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c) :
    ∃ a > 0, ∀ z, 0 < z → z ≤ 1 → ∀ vD vS, Reads f c z vD vS → a ≤ z^2*vD := by
  obtain ⟨A, a, V, -, ha, -, Hb⟩ := bounds h hne hc (cube_width c) (δ := 1/2) (by norm_num)
  refine ⟨a, ha, fun z hz hz1 vD vS hv => ?_⟩
  have key : ∀ ε > 0, a ≤ z^2*(vD + ε) := fun ε hε => by
    obtain ⟨κ, ρ, hκ, hρ, H⟩ := number_limit h hne hc (cube_width c) hz hz1 hv hε
    obtain ⟨n, a1, a2, a3⟩ := (H.and (Hb.and (width_window hc (show 0 < min ρ z by positivity)
      (cube_width c)))).exists
    obtain ⟨n2, hpos, hle, hone, -⟩ := a3
    obtain ⟨w1, w2⟩ := le_min_iff.mp hle
    obtain ⟨E, -, -, -, -, a2⟩ := a2
    generalize c*(n:ℝ)^(-(1/3):ℝ) = w at *
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hτ : 0 < min κ 1/(n*w) := by positivity
    have eτ : n*w*(min κ 1/(n*w)) = min κ 1 := by field_simp
    choose d hd hd' using fun k : Numbers w => exists_nearBest n hpos k.2.1 k.2.2 hτ
    obtain ⟨k, k1, k2⟩ := number_near hpos w2 hz1
    have b1 := (a1 _ d ⟨hd, hd'⟩ hτ.le (eτ.le.trans (min_le_left _ _)) k (by
      rw [abs_le]; constructor <;> linarith)).1
    obtain ⟨iL, -, b2, -⟩ := a2 _ d ⟨hd, hd'⟩ hτ.le (eτ.le.trans (min_le_right _ _))
    have := sampleLaw_prob h.h1 n
    have b3 := integral_mono (integrable_const a) (((iL k).const_mul (n*w)).const_mul ((k*w)^2)) (b2 k)
    rw [integral_const_mul, integral_const_mul] at b3
    simp only [integral_const, probReal_univ, one_smul] at b3
    have b4 := (abs_le.mp b1).2
    have k0 : 0 ≤ (k:ℕ)*w := by positivity
    have b5 : a ≤ (k*w)^2*(vD+ε) := b3.trans (by gcongr; linarith)
    have h0 : 0 ≤ vD + ε := by
      by_contra! hlt
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((k:ℕ)*w)) hlt.le]
    exact b5.trans (by gcongr)
  refine le_of_forall_pos_le_add fun ε hε => (key (ε/z^2) (by positivity)).trans_eq ?_
  field_simp

/-- **The slope is positive.** -/
theorem slope_pos (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {p μ : ℝ} (hp : IsPrice (sl f c) (ext f) μ p) : 0 < μ := by
  by_contra! hμ
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  obtain ⟨B, hB, hb⟩ := loss_bounded P hμ hp
  obtain ⟨a, ha, H⟩ := loss_low h hne hc
  let z := min (1/2) (a/(2*(B+1)))
  have hz : 0 < z := by positivity
  have hz1 : z ≤ 1/2 := min_le_left _ _
  have hz2 : z ≤ a/(2*(B+1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hz2
  obtain ⟨_, -, hs⟩ := P.support hz (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨s, -, hs⟩ := hs z le_rfl (by linarith)
  have h1 := H z hz (by linarith) _ _ (reads_price h (by rw [abs_of_pos hz]; linarith)
    (show IsPrice (sl f c) (ext f) z s from fun r => by have := hs r; linarith))
  have h2 : z^2*lossAt (sl f c) (ext f) s ≤ z^2*B := mul_le_mul_of_nonneg_left (hb s) (sq_nonneg z)
  nlinarith [mul_nonneg hz.le hB]

end OracleCount.CountCurve
