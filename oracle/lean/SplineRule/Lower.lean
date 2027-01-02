import SplineRule.WindowMean
import SplineRule.OneStepMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # No spline beats the rate

* `oracle_lower`: let `f` be a density in H^s that is not a polynomial of degree below `s` on [0,1]. Then the least
  loss of all fits, for cuts chosen with `f` and the sample in view, has mean at least c n^(-2s/(2s+1)). Separate
  pieces and smooth splines are both covered.
* `oneStep_beats`: the corrected pilot of `oneStep_rate` has a loss of smaller order than that.

There is a point x0 with f(x0) > 0 and f^(s)(x0) ≠ 0. Around it we put windows of length of order n^(-1/(2s+1)). By
`window_mean` each of them costs at least c/n in the mean. -/

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Finset Topology ENNReal Nat
noncomputable section
namespace SplineRule
variable {n s : ℕ} {f : Fun} {𝒱 : Set (Submodule ℝ Fun)}

/-! ## The point x0 -/

/-- Almost everywhere on the zero set of `h` the derivative is zero. -/
theorem deriv_zero (h : ℝ → ℝ) : ∀ᵐ x, h x = 0 → deriv h x = 0 := by
  have h1 := (countable_ofPred_isolated_within (s := {x | h x = 0})).ae_notMem volume
  filter_upwards [h1] with x hx hx0
  by_contra hd
  refine hx ⟨hx0, ?_⟩
  have h2 := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne (c := 0) hd
  rw [← empty_mem_iff_bot]
  have h3 : 𝓝[{x | h x = 0} \ {x}] x ≤ 𝓝[≠] x := nhdsWithin_mono _ fun y hy => hy.2
  filter_upwards [h3 h2, self_mem_nhdsWithin] with y hy1 hy2 using hy1 hy2.1

theorem iteratedDeriv_zero' (h : ℝ → ℝ) (k : ℕ) : ∀ᵐ x, h x = 0 → iteratedDeriv k h x = 0 := by
  induction k with
  | zero => exact .of_forall fun x hx => by simpa using hx
  | succ k ih =>
    filter_upwards [ih, deriv_zero (iteratedDeriv k h)] with x h1 h2 hx
    rw [iteratedDeriv_succ]; exact h2 (h1 hx)

/-- If f^(s) = 0 almost everywhere, then `f` is a polynomial of degree below `s`. -/
theorem eq_poly (hs : 1 ≤ s) (hf : Hs s f) (h : ∀ᵐ x, x ∈ Ioo (0:ℝ) 1 → iteratedDeriv s f x = 0) :
    ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨p, hp, h1⟩ := exists_taylor hf (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)
  refine ⟨p, hp, fun x hx => ?_⟩
  have h2 : ∫ t in x..1, (t - x) ^ m / m ! * iteratedDeriv (m + 1) f t = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [h, Measure.ae_ne volume 1] with t h3 h4 ht
    rw [uIoc_of_le hx.2] at ht
    rw [h3 ⟨hx.1.trans_lt ht.1, lt_of_le_of_ne ht.2 h4⟩, mul_zero]
  rw [h1 x hx, h2, mul_zero, add_zero]

/-- A point where `f` is positive, f^(s) is not zero, and f^(s) is close to its value there in mean square. -/
theorem exists_point (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x) :
    ∃ x₀ ∈ Ioo (0:ℝ) 1, 0 < f x₀ ∧ iteratedDeriv s f x₀ ≠ 0 ∧ ∀ ε > 0, ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      ∫ x in x₀ - ρ..x₀ + ρ, (iteratedDeriv s f x - iteratedDeriv s f x₀) ^ 2 ≤ 2 * ρ * ε := by
  set D := iteratedDeriv s f
  have hi1 := hf.square.int
  have hi2 : IntervalIntegrable (fun x => D x ^ 2) volume 0 1 := by
    simpa only [← sq] using Square.mul hf.square hf.square
  by_contra hcon
  refine hp (eq_poly hs hf ?_)
  filter_upwards [hi1.ae_hasDerivAt_integral, hi2.ae_hasDerivAt_integral, iteratedDeriv_zero' f s]
    with x h1 h2 h3 hx
  by_contra hD
  refine hcon ⟨x, hx, lt_of_le_of_ne (hd.nonneg x (Ioo_subset_Icc_self hx)) fun h => hD (h3 h.symm), hD, ?_⟩
  have hxu : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx
  have h0u : (0:ℝ) ∈ uIcc (0:ℝ) 1 := left_mem_uIcc
  have hder := ((h2 hxu 0 h0u).sub ((h1 hxu 0 h0u).const_mul (2 * D x))).add
    ((hasDerivAt_id' x).mul_const (D x ^ 2))
  have hder0 : HasDerivAt (fun y => (∫ t in (0:ℝ)..y, D t ^ 2) - 2 * D x * (∫ t in (0:ℝ)..y, D t) + y * D x ^ 2)
      0 x := by
    convert hder using 1; ring
  intro ε hε
  have h4 := (hasDerivAt_iff_isLittleO.mp hder0).def hε
  have h5 : Tendsto (fun ρ : ℝ => x + ρ) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun ρ : ℝ => x + ρ) (𝓝 0) (𝓝 (x + 0)) := (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have h6 : Tendsto (fun ρ : ℝ => x - ρ) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun ρ : ℝ => x - ρ) (𝓝 0) (𝓝 (x - 0)) := (continuous_const.sub continuous_id).tendsto 0
    rw [sub_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have hm := Icc_mem_nhds hx.1 hx.2
  filter_upwards [h5.eventually h4, h6.eventually h4, h5.eventually hm, h6.eventually hm, self_mem_nhdsWithin]
    with ρ k1 k2 k3 k4 hρ
  have hρ0 : 0 < ρ := hρ
  simp only [smul_zero, sub_zero, Real.norm_eq_abs, add_sub_cancel_left, sub_sub_cancel_left, abs_neg,
    abs_of_pos hρ0] at k1 k2
  have hu {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : y ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hsplit {e : ℝ → ℝ} (he : IntervalIntegrable e volume 0 1) :
      ∫ t in x - ρ..x + ρ, e t = (∫ t in (0:ℝ)..x + ρ, e t) - ∫ t in (0:ℝ)..x - ρ, e t :=
    (intervalIntegral.integral_interval_sub_left (he.mono_set (uIcc_subset_uIcc h0u (hu k3)))
      (he.mono_set (uIcc_subset_uIcc h0u (hu k4)))).symm
  have hI {e : ℝ → ℝ} (he : IntervalIntegrable e volume 0 1) : IntervalIntegrable e volume (x - ρ) (x + ρ) :=
    he.mono_set (uIcc_subset_uIcc (hu k4) (hu k3))
  have h7 : ∫ t in x - ρ..x + ρ, (D t - D x) ^ 2 =
      (∫ t in x - ρ..x + ρ, D t ^ 2) - 2 * D x * (∫ t in x - ρ..x + ρ, D t) + 2 * ρ * D x ^ 2 := by
    have h8 : ∫ t in x - ρ..x + ρ, D x ^ 2 = 2 * ρ * D x ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← h8, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hI hi2)
      ((hI hi1).const_mul _), ← intervalIntegral.integral_add ((hI hi2).sub ((hI hi1).const_mul _))
      intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [h7, hsplit hi1, hsplit hi2]
  have k5 := (abs_le.mp k1).2; have k6 := (abs_le.mp k2).1
  linarith

/-! ## Many windows -/

theorem sum_windows {e : Fun} (he : Square e) {a u b : ℝ} {N : ℕ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hN : a + N * u ≤ b)
    (hb : b ≤ 1) (G : Finset ℕ) (hG : G ⊆ Finset.range N) :
    ∑ i ∈ G, ∫ x in a + i * u..a + i * u + u, e x ^ 2 ≤ ∫ x in a..b, e x ^ 2 := by
  have hi : IntervalIntegrable (fun x => e x ^ 2) volume 0 1 := by simpa only [← sq] using Square.mul he he
  have hm {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun x => e x ^ 2) volume x y := hi.mono_set
    (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one]))
  have haN : a ≤ a + N * u := le_add_of_nonneg_right (by positivity)
  have hk {k : ℕ} (hk : k ≤ N) : a + k * u ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, le_trans (by gcongr) (hN.trans hb)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hG fun i _ _ =>
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _).trans ?_
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun x => e x ^ 2)
    (a := fun k : ℕ => a + k * u) (n := N) fun k hk' => hm (hk hk'.le) (hk hk')
  have h2 (i : ℕ) : a + i * u + u = a + (i + 1 : ℕ) * u := by push_cast; ring
  simp_rw [h2]
  rw [h1]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  exact intervalIntegral.integral_mono_interval le_rfl haN hN (.of_forall fun _ => sq_nonneg _)
    (hm ⟨ha, (haN.trans hN).trans hb⟩ ⟨ha.trans (haN.trans hN), hb⟩)

/-- Of the windows of length `u` in [a,a+2ρ], at least ρ/u have a small ∫ e². -/
theorem many_good {e : Fun} (he : Square e) {a ρ u θ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (hu : 0 < u) (huρ : u ≤ ρ / 2)
    (hb : a + 2 * ρ ≤ 1) (hθ : 0 < θ) (h : ∫ x in a..a + 2 * ρ, e x ^ 2 ≤ θ * (ρ / (2 * u))) :
    ∃ N : ℕ, a + N * u ≤ a + 2 * ρ ∧ ∃ G ⊆ Finset.range N, ρ / u ≤ #G ∧
      ∀ i ∈ G, ∫ x in a + i * u..a + i * u + u, e x ^ 2 ≤ θ := by
  classical
  set N : ℕ := ⌊2 * ρ / u⌋₊
  have hN1 : N * u ≤ 2 * ρ := (le_div_iff₀ hu).mp (Nat.floor_le (by positivity))
  have hN2 : 2 * ρ / u < N + 1 := Nat.lt_floor_add_one _
  have hab : a + N * u ≤ a + 2 * ρ := by linarith
  let P : ℕ → Prop := fun i => ∫ x in a + i * u..a + i * u + u, e x ^ 2 ≤ θ
  refine ⟨N, hab, (Finset.range N).filter P, Finset.filter_subset _ _, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  set bad := (Finset.range N).filter fun i => ¬ P i
  have hbad : (#bad : ℝ) ≤ ρ / (2 * u) := by
    have h5 := (sum_windows he ha hu.le hab hb bad (Finset.filter_subset _ _)).trans h
    have h6 : #bad • θ ≤ ∑ i ∈ bad, ∫ x in a + i * u..a + i * u + u, e x ^ 2 :=
      Finset.card_nsmul_le_sum _ _ _ fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le
    have h7 := h6.trans h5
    rw [nsmul_eq_mul, mul_comm] at h7
    exact le_of_mul_le_mul_left h7 hθ
  have h5 : #((Finset.range N).filter P) + #bad = N := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have h6 : (#((Finset.range N).filter P) : ℝ) + #bad = N := by exact_mod_cast h5
  have h7 : 1 ≤ ρ / (2 * u) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h8 : 2 * ρ / u = 2 * (ρ / u) := by ring
  have h9 : ρ / (2 * u) = (ρ / u) / 2 := by field_simp
  linarith

/-- A random lower bound for the loss of all fits, with a mean of the right order. -/
theorem exists_low (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∃ G : (Fin n → ℝ) → ℝ, Integrable G (sampling f n) ∧
      c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ) ≤ ∫ X, G X ∂sampling f n ∧
      ∀ X, (∀ i, X i ∈ Ico (0:ℝ) 1) → ∀ (Z : Finset ℝ) (V : Submodule ℝ Fun), IsSplineSpace s Z V →
        V ≤ pieces s Z → ∀ h, IsFit V X h → G X ≤ loss f h := by
  obtain ⟨x₀, hx₀, hf0, hD, hε⟩ := exists_point hs hd hf hp
  set D0 := iteratedDeriv s f x₀
  have hfs := hf.continuousOn.square
  have hs0 : (1:ℝ) ≤ s := by exact_mod_cast hs
  set μ := f x₀ / 2
  set F := 2 * f x₀
  have hμ : 0 < μ := by positivity
  have hF : 0 < F := by positivity
  have hκ := bumpConst_pos s
  have hK := windowConst_pos s
  have hb := polyConst_pos s
  have hc0 := lowConst_pos s hμ
  have hD2 : 0 < D0 ^ 2 := by positivity
  -- the number q
  obtain ⟨q, hq⟩ := exists_nat_ge ((2 * windowConst s ^ 2 * (1 + walkConst F) / (μ * bumpConst s / 2)) ^ 2 + 1)
  have hq1 : (1:ℝ) ≤ q := le_trans (by linarith [sq_nonneg (2 * windowConst s ^ 2 * (1 + walkConst F) /
    (μ * bumpConst s / 2))]) hq
  have hq0 : 0 < q := by exact_mod_cast zero_lt_one.trans_le hq1
  have h3 : 2 * windowConst s ^ 2 * (1 + walkConst F) ≤ μ * bumpConst s * √q / 2 := by
    have h4 := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right zero_le_one).trans hq)
    rw [div_le_iff₀ (by positivity)] at h4
    linarith
  set M : ℝ := q * (2 * s)
  have hM : 0 < M := by positivity
  -- the interval around x0
  have hcont : ContinuousAt f x₀ := hf.continuousOn.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)
  have hnear : ∀ᶠ x in 𝓝 x₀, μ ≤ f x ∧ f x ≤ F ∧ x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hcont.eventually (lt_mem_nhds (show μ < f x₀ by simp only [μ]; linarith)),
      hcont.eventually (gt_mem_nhds (show f x₀ < F by simp only [F]; linarith)), Icc_mem_nhds hx₀.1 hx₀.2]
      with x h1 h2 h3 using ⟨h1.le, h2.le, h3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨ρ, ⟨hρ, hρr⟩, hρε⟩ := (((show ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ∈ Ioo 0 r from Ioo_mem_nhdsGT hr).and
    (hε (polyConst s * D0 ^ 2 / (16 * M)) (by positivity)))).exists
  have hJ {x : ℝ} (hx : x ∈ Icc (x₀ - ρ) (x₀ + ρ)) : μ ≤ f x ∧ f x ≤ F ∧ x ∈ Icc (0:ℝ) 1 := by
    refine hball x ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hJ0 := (hJ ⟨le_rfl, by linarith⟩ : _ ∧ _ ∧ x₀ - ρ ∈ Icc (0:ℝ) 1).2.2.1
  have hJ1 := (hJ ⟨by linarith, le_rfl⟩ : _ ∧ _ ∧ x₀ + ρ ∈ Icc (0:ℝ) 1).2.2.2
  -- the scale
  set C1 : ℝ := 2 * (1 + windowConst s) ^ 2 * (μ * bumpConst s) * (polyConst s * D0 ^ 2 / 4)
  have hC1 : 0 < C1 := by positivity
  set A : ℝ := 1 + (3 * F ^ 2 + 4 * F) / C1
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have ht0 : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(1 / (2 * s + 1)) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hsm (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, M * (A * (n:ℝ) ^ (-(1 / (2 * s + 1)) : ℝ)) ≤ η := by
    have := ((ht0.const_mul A).const_mul M)
    rw [mul_zero, mul_zero] at this
    exact this.eventually_le_const hη
  refine ⟨ρ * lowConst s μ / (M * A), by positivity, ?_⟩
  filter_upwards [hsm (ρ / 2) (by positivity), hsm (μ * bumpConst s / 4 / F ^ 2) (by positivity),
    eventually_gt_atTop 0] with n g1 g2 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := (n:ℝ) ^ (-(1 / (2 * s + 1)) : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hn0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by rw [neg_nonpos]; positivity)
  have hpow (k : ℕ) : t ^ k = (n:ℝ) ^ (-(k / (2 * s + 1)) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; ring
  have hp1 : t ^ (2 * s + 1) = (n:ℝ)⁻¹ := by
    rw [hpow, ← Real.rpow_neg_one]; congr 1; push_cast; field_simp
  have hp2 : t ^ (2 * s) = (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ) := by rw [hpow]; push_cast; rfl
  have hp3 : n * t * t ^ (2 * s) = 1 := by
    have : n * t * t ^ (2 * s) = n * t ^ (2 * s + 1) := by ring
    rw [this, hp1, mul_inv_cancel₀ hn0.ne']
  have hnt : 1 ≤ n * t := by
    rw [← hp3]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht1)
  set δ : ℝ := A * t
  have hδ : 0 < δ := by positivity
  set u : ℝ := M * δ
  have hu : 0 < u := by positivity
  have huq : u = q * (2 * s * δ) := by simp only [u, M]; ring
  -- the windows
  set a : ℝ := x₀ - ρ
  have hJ2 : a + 2 * ρ = x₀ + ρ := by simp only [a]; ring
  obtain ⟨N, hab, good, hgN, hgood, hθ⟩ := many_good (hf.square.sub (memLp_const D0)) hJ0 hρ hu g1
    (hJ2.trans_le hJ1) (θ := polyConst s * D0 ^ 2 * δ / 4) (by positivity) (by
      rw [hJ2]; refine hρε.trans (le_of_eq ?_)
      simp only [u]; field_simp; norm_num)
  rw [hJ2] at hab
  have hwin (i : ℕ) (hi : i ∈ good) := by
    have hi3 : (i:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp (hgN hi)
    have hl : a ≤ a + i * u := le_add_of_nonneg_right (by positivity)
    have hr : a + i * u + u ≤ x₀ + ρ := le_trans (by nlinarith) hab
    have hin {x : ℝ} (hx : x ∈ Icc (a + i * u) (a + i * u + u)) := hJ ⟨hl.trans hx.1, hx.2.trans hr⟩
    refine window_mean (F := F) hs hd hf hn hq0 (hJ0.trans hl) hδ huq (hr.trans hJ1) hD hμ (fun x hx => (hin hx).1)
      (fun x hx => (hin hx).2.1) (hθ i hi) ?_ ?_ h3 ?_
    · have := (le_div_iff₀ (by positivity)).mp g2; linarith
    · calc (1:ℝ) ≤ n * t := hnt
        _ ≤ n * t * (2 * s * A) := le_mul_of_one_le_right (by positivity) (by nlinarith)
        _ = _ := by simp only [δ]; ring
    · have h5 : 2 * (1 + windowConst s) ^ 2 * (μ * bumpConst s) *
          (n * (polyConst s * D0 ^ 2 * δ ^ (2 * s + 1) / 4)) = C1 * A ^ (2 * s + 1) := by
        have h6 : (n:ℝ) * δ ^ (2 * s + 1) = A ^ (2 * s + 1) := by
          simp only [δ]; rw [mul_pow, hp1]; field_simp
        rw [← h6]; simp only [C1]; ring
      rw [h5]
      calc 3 * F ^ 2 + 4 * F = C1 * ((3 * F ^ 2 + 4 * F) / C1) := by field_simp
        _ ≤ C1 * A := by gcongr; exact le_add_of_nonneg_left zero_le_one
        _ ≤ _ := by gcongr; exact le_self_pow₀ hA (by omega)
  choose! g gi gm gb using hwin
  refine ⟨fun X => ∑ i ∈ good, g i X, integrable_finsetSum _ gi, ?_, fun X hX Z V hV hVZ h hh => ?_⟩
  · rw [integral_finsetSum _ gi, ← hp2]
    have h5 := Finset.card_nsmul_le_sum good (fun i => ∫ X, g i X ∂sampling f n) _ gm
    rw [nsmul_eq_mul] at h5
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hgood (by positivity)).trans h5)
    have h6 : t ^ (2 * s) = (n * t)⁻¹ := eq_inv_of_mul_eq_one_right hp3
    rw [h6]; simp only [u, δ]; field_simp
  · refine (Finset.sum_le_sum fun i hi => gb i hi X hX Z V hV hVZ h hh).trans ?_
    have he : Square (h - f) := (hV.fitSpace.square _ hh.mem).sub hfs
    exact (sum_windows he hJ0 hu.le hab hJ1 good hgN).trans
      (square_part he hJ0 (by linarith) hJ1)

/-! ## The theorem -/

/-- **No spline beats the rate.** Let `f` be a density in H^s that is not a polynomial of degree below `s` on [0,1].
Let each space of the class be made for some cuts `Z`, with pieces of degree below `s`. Then the mean of the least
loss, for cuts chosen with `f` and the sample in view, is at least c n^(-2s/(2s+1)). -/
theorem oracle_lower (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x) (h𝒱 : 𝒱.Nonempty)
    (hV : ∀ V ∈ 𝒱, ∃ Z, IsSplineSpace s Z V ∧ V ≤ pieces s Z) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) ≤
      ∫⁻ X, ENNReal.ofReal (best 𝒱 f X) ∂sampling f n := by
  obtain ⟨c, hc, h⟩ := exists_low hs hd hf hp
  have hfs := hf.continuousOn.square
  refine ⟨c, hc, h.mono fun n ⟨G, hi, hm, hG⟩ => ?_⟩
  calc ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) ≤ ENNReal.ofReal (∫ X, G X ∂sampling f n) :=
        ENNReal.ofReal_le_ofReal hm
    _ ≤ ENNReal.ofReal (∫ X, max (G X) 0 ∂sampling f n) :=
        ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part fun X => le_max_left _ _)
    _ = ∫⁻ X, ENNReal.ofReal (max (G X) 0) ∂sampling f n :=
        ofReal_integral_eq_lintegral_ofReal hi.pos_part (.of_forall fun X => le_max_right _ _)
    _ ≤ _ := by
        refine lintegral_mono_ae ((sampling_ae hd hfs).mono fun X hX => ?_)
        have : Nonempty 𝒱 := h𝒱.to_subtype
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
        refine ENNReal.ofReal_le_ofReal (le_ciInf fun V => ?_)
        obtain ⟨Z, h1, h2⟩ := hV V V.2
        exact hG X hX Z V h1 h2 _ (isFit_fit h1.fitSpace hX)

/-- **Separate pieces.** -/
theorem separate_lower (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) ≤
      ∫⁻ X, ENNReal.ofReal (best (separateSpaces s) f X) ∂sampling f n :=
  oracle_lower hs hd hf hp ⟨_, ∅, by simp, rfl⟩ fun V ⟨Z, _, h⟩ => ⟨Z, h ▸ .pieces hs Z, h.le⟩

/-- **Smooth splines.** -/
theorem smooth_lower (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) ≤
      ∫⁻ X, ENNReal.ofReal (best (smoothSpaces s) f X) ∂sampling f n :=
  oracle_lower hs hd hf hp ⟨_, ∅, by simp, rfl⟩ fun V ⟨Z, _, h⟩ =>
    ⟨Z, h ▸ .smooth hs Z, h ▸ fun _ hv => hv.1⟩

/-- **The pilot is better than the spline.** The pilot `g` of `oneStep_rate`, corrected on `K n` equal cells, has a mean
loss of smaller order than the best spline with cuts chosen with `f` and the sample in view. -/
theorem oneStep_beats (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x) (h𝒱 : 𝒱.Nonempty)
    (hV : ∀ V ∈ 𝒱, ∃ Z, IsSplineSpace s Z V ∧ V ≤ pieces s Z) {g : (n : ℕ) → (Fin n → ℝ) → Fun}
    (hg : ∀ n X, (∀ i, X i ∈ Ico (0:ℝ) 1) → Hs s (g n X))
    (h : Tendsto (fun n => ∫⁻ X, ENNReal.ofReal (loss (iteratedDeriv s f) (iteratedDeriv s (g n X)))
      ∂sampling f n) atTop (𝓝 0)) :
    ∃ K : ℕ → ℕ, (∀ n, 0 < K n) ∧
      Tendsto (fun n : ℕ => (∫⁻ X, ENNReal.ofReal (loss f (oneStep (pieces s (equalCuts (K n))) X (g n X)))
        ∂sampling f n) / ∫⁻ X, ENNReal.ofReal (best 𝒱 f X) ∂sampling f n) atTop (𝓝 0) := by
  obtain ⟨K, hK, h1⟩ := oneStep_rate hs hd hf hg h
  obtain ⟨c, hc, h2⟩ := oracle_lower hs hd hf hp h𝒱 hV
  refine ⟨K, hK, ?_⟩
  have h3 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal c)⁻¹) h1
    (.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'))
  rw [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (.of_forall fun _ => zero_le) ?_
  filter_upwards [h2, eventually_gt_atTop 0] with n h4 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < (n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have h5 : (ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)))⁻¹ =
      (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal ((n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ)) := by
    rw [Real.rpow_neg hn0.le, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_inv_of_pos hr, ENNReal.mul_inv
      (.inl (ENNReal.ofReal_pos.mpr hc).ne') (.inl ENNReal.ofReal_ne_top), inv_inv]
  calc _ ≤ _ / ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) := ENNReal.div_le_div_left h4 _
    _ = _ := by rw [ENNReal.div_eq_inv_mul, h5, mul_assoc]

end SplineRule
