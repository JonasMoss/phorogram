import ShortBins.Bounds
import Mathlib.Tactic

/-! # The perfect correction matches hindsight at least widths far below 1/n

The range is n^κ ≤ n² w ≤ n^(3/5-κ), for example w = n^(-3/2) or w = n^(-1.9). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {κ : ℝ} {w τ : ℕ → ℝ}
  {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}

theorem tolerance (h : Good f) (hr : InRange κ w)
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, τ n ≤ ε*rr f w n := by
  have h1 := hr.unit_small h.cst (q := τ) hτ
  filter_upwards [h1.eventually (gt_mem_nhds hε), h.scale hr] with n h2 ⟨_, hR⟩
  change τ n/rr f w n < ε at h2
  rw [div_lt_iff₀ hR] at h2; exact h2.le

theorem upper (h : Good f) (hr : InRange κ w)
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (hK : ∀ n, PerfectChoice f (c n) (K n)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n)/rr f w n ≤ 1 + η := by
  obtain ⟨δ, hδ, ε₁, hε₁, h1⟩ := central h hr (half_pos hη)
  obtain ⟨ε₂, hε₂, h2⟩ := outer h hr hδ (half_pos hη)
  filter_upwards [h1, h2, tolerance h hr hτ hε₁, tolerance h hr hτ hε₂, hr.w_pos, h.scale hr]
    with n ⟨T, T0, Ti, Tm, h1⟩ ⟨S, S0, Si, Sm, h2⟩ t1 t2 hw ⟨_, hR⟩
  have := sampleLaw_prob h.h1 n
  obtain ⟨i1, i2⟩ := int_aff Ti Si 1 1 1
  have h3 := integral_mono_ae (choice_int h.h1 hw hR (hc n) (hK n)) i1 (by
    filter_upwards [h1 (τ n) (c n) (K n) (hc n) t1 (hK n), h2 (τ n) (c n) (K n) (hc n) t2 (hK n)] with X g1 g2
    have := T0 X; have := S0 X
    rcases le_total (((K n X:ℕ):ℝ)) (δ*uu w n) with hk | hk
    · have := g1 hk; linarith
    · have := g2 hk; linarith)
  rw [i2] at h3
  rw [← integral_div]
  change ∫ X, los f (rr f w n) (c n) (K n X) X ∂sampleLaw f n ≤ _
  linarith

theorem hind_int (h : H1Density f) {n : ℕ} {v t : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    {d : ∀ k : Numbers v, (Fin n → ℝ) → Fin (k + 1) → ℝ} (hd : Fits v t d) :
    Integrable (hindsight f d) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  have := numbers_finite hv
  let o : Numbers v := ⟨1, le_rfl, by simpa using hv1⟩
  obtain ⟨M, hM⟩ := los_bound h hv one_pos hd
  refine Integrable.of_bound (Measurable.iInf fun k => hd.loss_meas hv h k).aestronglyMeasurable M
    (ae_of_all _ fun X => ?_)
  obtain ⟨j, hj⟩ := hindsight_attained (f := f) (c := d) hv X o
  rw [← hj, Real.norm_of_nonneg (show 0 ≤ listLoss f d j X from histLoss_nonneg _ _ _)]
  have := hM j X
  rwa [los, div_one] at this

theorem lower (h : Good f) (hr : InRange κ w)
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, 1 - η ≤ (∫ X, hindsight f (c n) X ∂sampleLaw f n)/rr f w n := by
  obtain ⟨ε, hε, h1⟩ := hind_low h hr hη
  filter_upwards [h1, tolerance h hr hτ hε, hr.w_pos, h.scale hr, hr.nw.eventually (gt_mem_nhds one_pos),
    eventually_ge_atTop 1] with n ⟨T, Ti, Tm, h1⟩ t1 hw ⟨_, hR⟩ hnw hn
  have := sampleLaw_prob h.h1 n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw1 : w n ≤ 1 := (le_mul_of_one_le_left hw.le hn1).trans hnw.le
  obtain ⟨i1, i2⟩ := int_aff Ti Ti 1 (-1) 0
  let o : Numbers (w n) := ⟨1, le_rfl, by simpa using hw1⟩
  have h3 := integral_mono_ae i1 ((hind_int h.h1 hw hw1 (hc n)).div_const (rr f w n)) (by
    filter_upwards [h1 (τ n) (c n) (hc n) t1] with X g
    obtain ⟨j, hj⟩ := hindsight_attained (f := f) (c := c n) hw X o
    rw [← hj]
    have := g j
    change _ ≤ los f (rr f w n) (c n) j X
    linarith)
  rw [i2, integral_div] at h3
  linarith

/-- The two mean losses in units of the least loss. -/
theorem both (h : Good f) (hr : InRange κ w)
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (hK : ∀ n, PerfectChoice f (c n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n)/rr f w n) atTop (𝓝 1) ∧
    Tendsto (fun n => (∫ X, hindsight f (c n) X ∂sampleLaw f n)/rr f w n) atTop (𝓝 1) := by
  have hle : ∀ᶠ n in atTop, (∫ X, hindsight f (c n) X ∂sampleLaw f n)/rr f w n ≤
      (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n)/rr f w n := by
    filter_upwards [hr.w_pos, h.scale hr, hr.nw.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1]
      with n hw ⟨_, hR⟩ hnw hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hw1 : w n ≤ 1 := (le_mul_of_one_le_left hw.le hn1).trans hnw.le
    refine div_le_div_of_nonneg_right (integral_mono (hind_int h.h1 hw hw1 (hc n)) ?_
      fun X => hindsight_le X _) hR.le
    have := choice_int h.h1 hw one_pos (hc n) (hK n)
    simpa only [los, div_one] using this
  constructor <;> refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [lower h hr hτ hc (show 0 < (1-a)/2 by linarith), hle] with n h1 h2
    linarith
  · filter_upwards [upper h hr hτ hc hK (show 0 < (a-1)/2 by linarith)] with n h1
    linarith
  · filter_upwards [lower h hr hτ hc (show 0 < (1-a)/2 by linarith)] with n h1
    linarith
  · filter_upwards [upper h hr hτ hc hK (show 0 < (a-1)/2 by linarith), hle] with n h1 h2
    linarith

/-- The constant of the least loss. -/
theorem const_eq (h : Good f) : (4*ShortBins.cst f)^(1/3:ℝ) =
    (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))/3^(1/3:ℝ) := by
  have h0 : 0 < FewKnots.slopeI f := Tolerance.slopeInt_pos h.h1 h.uneven
  have e : 4*ShortBins.cst f = FewKnots.slopeI f^3/3 := by unfold ShortBins.cst; ring
  rw [e, Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  norm_num; rfl

/-- **The perfect correction at least widths far below 1/n.** Let f be a density on [0,1] that is
absolutely continuous with a square-integrable derivative, positive, and not uniform. Let the least
width w satisfy n^κ ≤ n² w ≤ n^(3/5-κ) for all large n, for some κ > 0. For every k with k w ≤ 1 fit
k bins of width at least w, with a training score within τ of the least possible, where
(n² w)^(2/3) τ → 0. Let K minimise the training score plus its exact mean gap to the test score.

Then the mean loss at K divided by the mean of the least loss over k tends to one. Both, times
(n² w)^(2/3), tend to 3^(-1/3) ∫ |f'|^(2/3). -/
theorem perfect_short (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hκ : 0 < κ)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n ∧ n^2*w n ≤ (n:ℝ)^(3/5-κ))
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (hK : ∀ n, PerfectChoice f (c n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))/3^(1/3:ℝ))) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))/3^(1/3:ℝ))) := by
  have hg : Good f := ⟨h, hpos, hne⟩
  have hr : InRange κ w := ⟨hκ, hw⟩
  obtain ⟨h1, h2⟩ := both hg hr hτ hc hK
  have key {q : ℕ → ℝ} (hq : Tendsto (fun n => q n/rr f w n) atTop (𝓝 1)) :
      Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*q n) atTop
        (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))/3^(1/3:ℝ))) := by
    have h3 := hq.const_mul ((4*ShortBins.cst f)^(1/3:ℝ))
    rw [mul_one, const_eq hg] at h3
    refine h3.congr' ?_
    filter_upwards [hr.u_one, hg.scale hr] with n hu ⟨_, hR⟩
    rw [← const_eq hg, ← unit_eq hg.cst (show 0 < uu w n by linarith)]
    change rr f w n*uu w n^(2/3:ℝ)*(q n/rr f w n) = uu w n^(2/3:ℝ)*q n
    field_simp
  refine ⟨?_, key h1, key h2⟩
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [hg.scale hr] with n ⟨_, hR⟩
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hR.ne']

end OracleCount.ShortBins
