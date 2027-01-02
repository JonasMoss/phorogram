module

public import SquareRisk.Facts.Near

/-! # A slope almost everywhere, without a bound

The proofs of `RoughRisk/Slope/Good.lean` and `RoughRisk/Slope/Bound.lean`. -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f g : ℝ → ℝ} {S : Set ℝ} {c e K V x d r : ℝ} {C : ℝ≥0}

/-- **f - g is small in the mean square near a density point.** -/
theorem ext_close (h : Loc f) (hK : 0 ≤ K) (hg : LipschitzWith C g) (hfg : EqOn f g S)
    (hS : ∀ s ∈ S, Flat f c e K s ∧ Leb f s) (hx : x ∈ Ioo c e)
    (hd : Tendsto (fun r => volume (S ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r : ℝ => (∫ y in (x-r)..(x+r), (f y - g y)^2) / r^3) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 8*(34*K^2 + 2*C^2) / (N:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hNε, hN⟩ := ((h1.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  filter_upwards [gap_small hd hN, Ioo_mem_nhdsGT (show 0 < min (x-c) (e-x) from
    lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))] with r hr ⟨(hr0 : 0 < r), hr1⟩
  have hr2 := hr1.trans_le (min_le_left _ _)
  have hr3 := hr1.trans_le (min_le_right _ _)
  have hi := sub_sq_ii h hg.continuous
  let p : ℕ → ℝ := fun i => x - r + i*(2*r/N)
  have hp0 : p 0 = x - r := by simp [p]
  have hpN : p N = x + r := by simp only [p]; field_simp; ring
  have hps (i : ℕ) : p (i+1) = p i + 2*r/N := by simp only [p]; push_cast; ring
  have hL : 0 < 2*r/N := by positivity
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := N) (a := p)
    fun k _ => hi (p k) (p (k+1))
  have hpc (i : ℕ) (hiN : i ∈ Finset.range N) :
      ∫ y in (p i)..(p (i+1)), (f y - g y)^2 ≤ (34*K^2 + 2*C^2) * (2*r/N)^3 := by
    have h2 : x - r ≤ p i := by
      simp only [p]; have : 0 ≤ (i:ℝ)*(2*r/N) := by positivity
      linarith
    have h3 : p (i+1) ≤ x + r := by
      rw [← hpN]; simp only [p]
      have : ((i+1:ℕ):ℝ) ≤ N := by exact_mod_cast Finset.mem_range.mp hiN
      gcongr
    rw [hps] at h3 ⊢
    obtain ⟨s, hs, hs'⟩ := hr (p i) h2 h3
    have := piece_close h hK hg (by linarith) (by linarith) (by linarith) hs' (hS s hs).1 (hS s hs).2
      (hfg hs)
    rwa [add_sub_cancel_left] at this
  rw [hp0, hpN] at hsum
  have h4 := Finset.sum_le_sum hpc
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  have h5 : 0 ≤ ∫ y in (x-r)..(x+r), (f y - g y)^2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  refine h4.trans_lt ?_
  have h6 : (N:ℝ) * ((34*K^2 + 2*C^2) * (2*r/N)^3) = 8*(34*K^2 + 2*C^2) / (N:ℝ)^2 * r^3 := by
    field_simp; ring
  rw [h6]
  gcongr

/-- f has the slope of g at x. -/
theorem slopeAt_of_close (h : Loc f) (hg : Continuous g) (hfg : f x = g x)
    (hd : HasDerivAt g d x)
    (hc : Tendsto (fun r : ℝ => (∫ y in (x-r)..(x+r), (f y - g y)^2) / r^3) (𝓝[>] 0) (𝓝 0)) :
    SlopeAt f x d := by
  have h1 := (hc.const_mul 2).add ((slopeAt_of_hasDerivAt hd).const_mul 2)
  simp only [mul_zero, add_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _)
      (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have i1 := (sub_sq_ii h hg (x-r) (x+r)).const_mul 2
    have i2 : IntervalIntegrable (fun y => 2*(g y - g x - d*(y-x))^2) volume (x-r) (x+r) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i3 : IntervalIntegrable (fun y => (f y - f x - d*(y-x))^2) volume (x-r) (x+r) := by
      have := sub_sq_ii h (v := fun y => f x + d*(y-x)) (by fun_prop) (x-r) (x+r)
      simpa only [sub_sub] using this
    have h2 := intervalIntegral.integral_mono_on (by linarith) i3 (i1.add i2) fun y _ => by
      rw [hfg]
      nlinarith [sq_nonneg (f y - g y - (g y - g x - d*(y-x)))]
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h2
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    gcongr

/-- **A slope almost everywhere.** -/
theorem ae_slope (h : Loc f) (hc : 0 ≤ c) (he : e ≤ 1) (hV : RoughOn f c e V) :
    ∀ᵐ x, x ∈ Ioo c e → SlopeAt f x (RoughRisk.slope f x) := by
  have h1 : ∀ᵐ x, ∀ K : ℕ, x ∈ {x | x ∈ Ioo c e ∧ Flat f c e K x ∧ Leb f x} →
      SlopeAt f x (RoughRisk.slope f x) := by
    refine ae_all_iff.mpr fun K => ?_
    set S := {x | x ∈ Ioo c e ∧ Flat f c e K x ∧ Leb f x}
    have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have hl : LipschitzOnWith (8*K : ℝ≥0) f S := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.dist_eq]
      push_cast
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]
        exact flat_lip h hK hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2 hxy
      · simp [hxy]
      · rw [abs_sub_comm (f x), abs_of_pos (sub_pos.mpr hxy)]
        exact flat_lip h hK hy.1 hx.1 hy.2.1 hy.2.2 hx.2.1 hx.2.2 hxy
    obtain ⟨g, hg, hfg⟩ := hl.extend_real
    filter_upwards [hg.ae_differentiableAt_real,
      ae_imp_of_ae_restrict (Besicovitch.ae_tendsto_measure_inter_div volume S)] with x h2 h3 hx
    exact (slopeAt_of_close h hg.continuous (hfg hx) h2.hasDerivAt
      (ext_close h hK hg hfg (fun s hs => hs.2) hx.1 (h3 hx))).slopeAt
  filter_upwards [h1, ae_flat hc he hV, ae_leb h] with x h2 h3 h4 hx
  obtain ⟨K, hK⟩ := h3 hx
  exact h2 K ⟨hx, hK, h4⟩

/-- **The bias of the short intervals around x** is at least about d²/12 times the cubed length. -/
theorem bias_ge (hs : SlopeAt f x d) (h : Loc f) {t : ℝ} (ht : t < d^2/12) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ l, l ≤ x → x ≤ l+L → t*L^3 ≤ bias f l (l+L) := by
  obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, 0 < s ∧ (1+s)*t < d^2/12 := by
    refine ⟨(d^2/12-t)/(2*(|t|+1)), div_pos (by linarith) (by positivity), ?_⟩
    have h1 : (d^2/12-t)/(2*(|t|+1)) * t ≤ (d^2/12-t)/2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self t]
    linarith
  have hε : 0 < (d^2/12 - (1+s)*t)/(1+1/s) := div_pos (by linarith) (by positivity)
  filter_upwards [hs.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with L h1 (hL : 0 < L) l hl hr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  set m := (prim f (l+L) - prim f l)/(l+L-l)
  have i1 : IntervalIntegrable (fun y => (f y - f x - d*(y-x))^2) volume (x-L) (x+L) := by
    simpa only [sub_sub] using sub_sq_ii h (v := fun y => f x + d*(y-x)) (by fun_prop) (x-L) (x+L)
  have i2 : IntervalIntegrable (fun y => (f y - f x - d*(y-x))^2) volume l (l+L) := by
    simpa only [sub_sub] using sub_sq_ii h (v := fun y => f x + d*(y-x)) (by fun_prop) l (l+L)
  have h2 : ∫ y in l..(l+L), (f y - f x - d*(y-x))^2 ≤
      ∫ y in (x-L)..(x+L), (f y - f x - d*(y-x))^2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun _ => sq_nonneg _) i1
  have h3 := line_bias (f x - d*x - m) d l L hL.le
  have h4 := intervalIntegral.integral_mono_on (by linarith : l ≤ l+L)
    (Continuous.intervalIntegrable (by fun_prop) _ _ :
      IntervalIntegrable (fun y => (f x - d*x - m + d*y)^2) volume l (l+L))
    (((h.sq_int m l (l+L)).const_mul (1+s)).add (i2.const_mul (1+1/s))) fun y _ => by
      have h5 : 0 ≤ 1/s*(s*(f y - m) + (f y - f x - d*(y-x)))^2 := by positivity
      have h6 : (1+s)*(f y - m)^2 + (1+1/s)*(f y - f x - d*(y-x))^2 - (f x - d*x - m + d*y)^2 =
        1/s*(s*(f y - m) + (f y - f x - d*(y-x)))^2 := by field_simp; ring
      linarith
  rw [intervalIntegral.integral_add ((h.sq_int m l (l+L)).const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h4
  change _ ≤ (1+s)*bias f l (l+L) + _ at h4
  have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+1/s)
  have h8 : (1+s)*(t*L^3) ≤ (1+s)*bias f l (l+L) := by nlinarith
  exact le_of_mul_le_mul_left h8 (by linarith)

end OracleCount.SquareRisk.Facts
