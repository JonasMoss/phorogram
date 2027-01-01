module

public import RoughRisk.Slope.Near

/-! # The slope at a density point of the flat points

f is Lipschitz on the set S of flat Lebesgue points. Let g be a Lipschitz extension. Near a density
point x of S every interval of length 2r/N in (x-r,x+r) contains a point of S. On each of them
∫(f-g)² is at most a constant times (r/N)³. So ∫(f-g)² over (x-r,x+r) is o(r³), and f has the
slope of g at x. -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f g : ℝ → ℝ} {S : Set ℝ} {M c e K x d a b r : ℝ} {C : ℝ≥0} {N : ℕ}

/-- Close to a density point of S there are no long intervals without points of S. -/
theorem gap_small (hS : Tendsto (fun r => volume (S ∩ closedBall x r) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 1)) (hN : 0 < N) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a, x-r ≤ a → a + 2*r/N ≤ x+r →
      ∃ s ∈ S, s ∈ Icc a (a + 2*r/N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : 1/(N:ℝ) ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hN
  have h1 : ENNReal.ofReal (1 - 1/N) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by have : 0 < 1/(N:ℝ) := by positivity
                                                         linarith)
  filter_upwards [hS.eventually (lt_mem_nhds h1), self_mem_nhdsWithin] with r h2 (hr : 0 < r) a ha hb
  by_contra hno
  push Not at hno
  refine h2.not_ge ?_
  have hsub : S ∩ closedBall x r ⊆ Icc (x-r) (x+r) \ Icc a (a + 2*r/N) := fun s hs =>
    ⟨by rw [← Real.closedBall_eq_Icc]; exact hs.2, hno s hs.1⟩
  have hL : 0 ≤ 2*r/N := by positivity
  have h3 : volume (S ∩ closedBall x r) ≤ ENNReal.ofReal ((1 - 1/N) * (2*r)) := by
    refine (measure_mono hsub).trans ?_
    rw [measure_sdiff (Icc_subset_Icc ha hb) measurableSet_Icc.nullMeasurableSet (by simp),
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_sub _ (by linarith)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  rw [Real.volume_closedBall]
  refine ENNReal.div_le_of_le_mul (h3.trans_eq ?_)
  rw [ENNReal.ofReal_mul (by linarith)]

/-- f and g are close in the mean square on an interval with a point of S. -/
theorem piece_close (h : BDens f M) (hK : 0 ≤ K) (hg : LipschitzWith C g) (hab : a < b) (hc : c ≤ a)
    (he : b ≤ e) {s : ℝ} (hs : s ∈ Icc a b) (hF : Flat f c e K s) (hL : Leb f s) (hfg : f s = g s) :
    ∫ y in a..b, (f y - g y)^2 ≤ (34*K^2 + 2*C^2) * (b-a)^3 := by
  have h1 := sq_near h hK hF hL hc hab he hs.1 hs.2
  have h0 := sub_pos.mpr hab
  have h2 := intervalIntegral.integral_mono_on hab.le (sub_sq_ii h hg.continuous a b)
    (((h.sq_int (f s) a b).const_mul 2).add (intervalIntegrable_const (c := 2*(C*(b-a))^2)))
    fun y hy => by
      have h3 := hg.dist_le_mul y s
      rw [Real.dist_eq, Real.dist_eq] at h3
      have h4 : |y - s| ≤ b - a := abs_le.mpr ⟨by linarith [hy.1, hs.2], by linarith [hy.2, hs.1]⟩
      have h5 : (g y - g s)^2 ≤ (C*(b-a))^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h3.trans (by gcongr)) 2
      change (f y - g y)^2 ≤ 2*(f y - f s)^2 + 2*(C*(b-a))^2
      rw [hfg]
      nlinarith [sq_nonneg (f y - g s + (g y - g s))]
  rw [intervalIntegral.integral_add ((h.sq_int (f s) a b).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h2
  nlinarith

/-- **f - g is small in the mean square near a density point.** -/
theorem ext_close (h : BDens f M) (hK : 0 ≤ K) (hg : LipschitzWith C g) (hfg : EqOn f g S)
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
theorem slopeAt_of_close (h : BDens f M) (hg : Continuous g) (hfg : f x = g x)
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

end OracleCount.RoughRisk
