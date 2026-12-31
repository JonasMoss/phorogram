import ShortBins.Fit
import ShortBins.Levels
import ShortBins.Grid
import Mathlib.Tactic

/-! # Numbers of bins between a multiple of u and 1/(2w)

The score grows with the number of bins, its mean is of order one or more, and its variance is of
order 1/u times the mean. So one variable of small mean controls all these scores (`mid`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {κ : ℝ} {w : ℕ → ℝ}

theorem law_eq (h : H1Density f) (n : ℕ) : sampleLaw (ext f) n = sampleLaw f n := by
  unfold sampleLaw; rw [h.law_ext]

/-- More bins, up to 1/(2v), do not lower the best score. -/
theorem grow {n j k : ℕ} {v σ : ℝ} (hv : 0 < v) {X : Fin n → ℝ} {d : Fin (j+1) → ℝ} (hd : NearBest v σ X d)
    (hkj : k ≤ j) (hj : 2*(j*v) ≤ 1) {l : List (ℝ × ℝ)} (hl : Chain v 0 1 l) (hk : l.length = k) :
    total (gain X) l ≤ -score X (cutBins d) + σ := by
  have h1 := (hl.cap_ge hv).1
  have h2 : 2*(j:ℝ) ≤ (1-0)/v := by rw [sub_zero, le_div_iff₀ hv]; linarith
  have h3 : j ≤ cap v l := by
    have : (k:ℝ) ≤ j := by exact_mod_cast hkj
    rw [hk] at h1
    have : (j:ℝ) ≤ cap v l := by linarith
    exact_mod_cast this
  obtain ⟨l', a1, a2, a3⟩ := hl.refine hv (gain_splits X) j (by omega) h3
  obtain ⟨e, b1, b2⟩ := to_cuts a1 a2
  have h4 := hd.best e b1
  have h5 := gain_cuts (b1.cuts hv) X
  rw [b2] at h5
  linarith

theorem InRange.u_third (hr : InRange κ w) :
    ∀ᶠ n : ℕ in atTop, uu w n^(-(1/3):ℝ) ≤ (n:ℝ)^(-(κ/3)) := by
  filter_upwards [hr.mem, hr.u_one, eventually_gt_atTop 0] with n h2 hu hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : ((n:ℝ)^κ)^(-(1/3):ℝ) = (n:ℝ)^(-(κ/3)) := by
    rw [← Real.rpow_mul hn'.le]; ring_nf
  rw [← h3]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h2.1 (by norm_num)

theorem log_rate {κ : ℝ} (hκ : 0 < κ) (A B : ℝ) :
    Tendsto (fun n : ℕ => (A*Real.log n + B)*(n:ℝ)^(-(κ/3))) atTop (𝓝 0) := by
  have hk : 0 < κ/3 := by positivity
  have h2 := ((isLittleO_log_rpow_atTop hk).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have h3 := (tendsto_rpow_neg_atTop hk).comp tendsto_natCast_atTop_atTop
  have h4 := (h2.const_mul A).add (h3.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp]
  rw [Real.rpow_neg (Nat.cast_nonneg n)]; ring

theorem log_small (hr : InRange κ w) (h : Good f) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => (A*Real.log n + B)*(1/uu w n)/rr f w n) atTop (𝓝 0) := by
  refine hr.unit_small h.cst (q := fun n => (A*Real.log n + B)*(1/uu w n)) ?_
  have e : ∀ᶠ n in atTop, uu w n^(2/3:ℝ)*((A*Real.log n + B)*(1/uu w n)) =
      (A*Real.log n + B)*uu w n^(-(1/3):ℝ) := by
    filter_upwards [hr.u_one] with n hu
    have hu0 : 0 < uu w n := by linarith
    have : uu w n^(-(1/3):ℝ) = uu w n^(2/3:ℝ)*(1/uu w n) := by
      rw [show (-(1/3):ℝ) = 2/3 - 1 by norm_num, Real.rpow_sub_one hu0.ne']; ring
    rw [this]; ring
  refine Tendsto.congr' (e.mono fun _ h => h.symm) ?_
  refine squeeze_zero' ?_ ?_ (log_rate hr.pos A B)
  · filter_upwards [hr.u_one] with n hu
    have hu0 : 0 < uu w n := by linarith
    have := Real.log_natCast_nonneg n
    positivity
  · filter_upwards [hr.u_third] with n h1
    have := Real.log_natCast_nonneg n
    gcongr

/-- One over n² is small in every unit used here. -/
theorem InRange.tiny (hr : InRange κ w) (h : Good f) : Tendsto (fun n : ℕ => 1/(n:ℝ)^2/rr f w n) atTop (𝓝 0) := by
  refine hr.unit_small h.cst (q := fun n => 1/(n:ℝ)^2) ?_
  refine (hr.power (a := 2/3) (b := 2) (by norm_num) (by norm_num)).congr fun n => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_ofNat, one_div]

/-- The mean of the score is at least a constant. -/
theorem mean_low (h : Good f) (hr : InRange κ w) {δ : ℝ} (hδ : 0 < δ) : ∃ a > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (k : ℕ) (d : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable d → (∀ X, NearBest (w n) (1/n^2) X (d X)) →
      δ*uu w n ≤ k → 2*(k*w n) ≤ 1 → a ≤ ∫ X, (minus d X - sq2 f) ∂sampleLaw f n := by
  obtain ⟨δ₁, hδ₁, hfar⟩ := far_low h hr (η := 1/8) (by norm_num)
  set a := min δ δ₁ with ha
  have ha0 : 0 < a := by positivity
  refine ⟨a/4, by positivity, ?_⟩
  have hc := h.cst
  have t1 : Tendsto (fun n : ℕ => 1/(n:ℝ)^2) atTop (𝓝 0) := by
    exact (tendsto_const_nhds (x := (1:ℝ))).div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hfar, facts h.h1 h.uneven hr one_pos, hr.u_top.eventually_ge_atTop (2/a),
    h.best_small hr (16/a), t1.eventually (gt_mem_nhds (show (0:ℝ) < a/4 by positivity)), hr.w_pos,
    h.scale hr, hr.u_one] with n hfar ⟨Y, Y0, Yi, Ym, Yf⟩ h1 h2 h3 hw ⟨hB, hR⟩ hu1 k d hdm hd hk1 hk2
  have := sampleLaw_prob h.h1 n
  have hu : 0 < uu w n := by linarith
  rw [div_le_iff₀ ha0] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ ha0] at h2
  set k₀ := ⌊a*uu w n⌋₊ with hk₀
  have f1 : (k₀:ℝ) ≤ a*uu w n := Nat.floor_le (by positivity)
  have f2 : a*uu w n < k₀+1 := Nat.lt_floor_add_one _
  have hk0k : k₀ ≤ k := by
    have : (k₀:ℝ) ≤ k := f1.trans (le_trans (by gcongr; exact min_le_left _ _) hk1)
    exact_mod_cast this
  set x := k₀/bb f w n with hx
  have hx8 : 8 ≤ x := by rw [hx, le_div_iff₀ hB]; linarith
  obtain ⟨Z, Z0, Zi, Zm, Zt⟩ := hfar k₀ (by linarith) (f1.trans (by gcongr; exact min_le_right _ _))
  have hrx : a ≤ rr f w n*x := by
    have h4 := price hc hu
    change 4/uu w n = rr f w n*(2/bb f w n) at h4
    have e : rr f w n*x = 4/uu w n*k₀/2 := by rw [h4, hx]; ring
    rw [e, le_div_iff₀ two_pos, div_mul_eq_mul_div, le_div_iff₀ hu]
    linarith
  have hQi : Integrable (minus d) (sampleLaw f n) :=
    Integrable.of_bound (minus_meas hw hdm hd).aestronglyMeasurable (1/w n) (ae_of_all _ fun X => by
      have hb : 0 ≤ minus d X ∧ minus d X ≤ 1/w n := gain_le hw (hd X).wide X
      rw [Real.norm_of_nonneg hb.1]; exact hb.2)
  have key : ∀ᵐ X ∂sampleLaw f n, rr f w n*(x - x/8 - 1/16 - Z X - Y X) - 1/(n:ℝ)^2 ≤ minus d X - sq2 f := by
    filter_upwards [Yf] with X hX
    obtain ⟨l, l1, l2, l3⟩ := Zt X
    have c1 := (hX l l1).1
    change |2*total (cross (ext f) X) l/rr f w n| ≤ _ at c1
    have g1 := grow hw (hd X) hk0k hk2 l1 l2
    have g2 : 4/x^2 ≤ 1/16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have g3 : risk f X l/rr f w n ≤ -(x - x/8 - 1/16 - Z X - Y X) := by linarith
    rw [div_le_iff₀ hR] at g3
    unfold risk at g3
    change square (ext f) (0, 1) - _ ≤ _ at g3
    unfold minus sq2
    linarith
  have i1 : Integrable (fun X => rr f w n*(x - x/8 - 1/16 - Z X - Y X) - 1/(n:ℝ)^2) (sampleLaw f n) := by
    fun_prop
  have h5 := integral_mono_ae i1 (hQi.sub (integrable_const _)) key
  have e : ∫ X, (rr f w n*(x - x/8 - 1/16 - Z X - Y X) - 1/(n:ℝ)^2) ∂sampleLaw f n =
      rr f w n*(x - x/8 - 1/16 - ∫ X, Z X ∂sampleLaw f n - ∫ X, Y X ∂sampleLaw f n) - 1/(n:ℝ)^2 := by
    rw [integral_sub (by fun_prop) (by fun_prop), integral_const_mul, integral_sub (by fun_prop) (by fun_prop),
      integral_sub (by fun_prop) (by fun_prop)]
    simp
  rw [e] at h5
  have h6 : rr f w n*(x/2) ≤ rr f w n*(x - x/8 - 1/16 - ∫ X, Z X ∂sampleLaw f n - ∫ X, Y X ∂sampleLaw f n) := by
    gcongr; linarith
  refine le_trans ?_ h5
  linarith

end OracleCount.ShortBins
