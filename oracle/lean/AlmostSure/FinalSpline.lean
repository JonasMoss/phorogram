module

public import AlmostSure.FinalMain
public import GeneralPilot.Spline
import Mathlib.Tactic

/-! # Linear splines as pilots along almost every sequence

For linear splines on about n^{1/3} cells the slope condition follows from the distance to f, for
each sequence. So Theorem 2 applies on every sequence along which n^{2/3}‖g_n - f‖² tends to zero.
For the cross-validated spline this limit is known in mean, not almost surely. It is a hypothesis
here. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {τ : ℕ → ℝ} {J : ℕ → ℕ}

/-- The fixed part of the slope error of a spline: the slopes of the interpolant of f. -/
def splineErr (f : ℝ → ℝ) (J : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ := |deriv (nodal (J n) f) x - deriv f x|

theorem splineErr_int (h : H1Density f) (J : ℕ → ℕ) (n : ℕ) :
    IntervalIntegrable (splineErr f J n) volume 0 1 :=
  ((hatSum_ac (J n) _ 0 1).intervalIntegrable_deriv.sub h.ac.intervalIntegrable_deriv).abs

theorem splineErr_lim (h : H1Density f)
    (hJ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/2 ≤ J n ∧ (J n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ)) :
    Tendsto (fun n => ∫ x in (0:ℝ)..1, splineErr f J n x) atTop (𝓝 0) :=
  (slope_tendsto_L1 h).comp (spline_size hJ)

/-- **Close splines have good slopes**, for one sequence of coefficients. -/
theorem spline_pathClose (h : H1Density f)
    (hJ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/2 ≤ J n ∧ (J n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ))
    {c : ℕ → ℕ → ℝ} (hc : Tendsto (fun n : ℕ =>
      (n:ℝ)^(1/3:ℝ) * √(sqDist (hatSum (J n) (c n)) f)) atTop (𝓝 0)) :
    PathClose f (splineErr f J) fun n => hatSum (J n) (c n) := by
  have hsize := spline_size hJ
  have hfc : ContinuousOn f (Icc 0 1) := by simpa using h.ac.continuousOn
  let W (n : ℕ) (x : ℝ) : ℝ :=
    √(windowSq (J n) ((n:ℝ)^(-(1/3):ℝ)) (diffCoef (J n) f (c n)) x)
  have hW0 (n : ℕ) (x : ℝ) : 0 ≤ W n x := Real.sqrt_nonneg _
  refine ⟨Eventually.of_forall fun n => hatSum_ac _ _ _ _, hc, W, fun n => ?_, hW0, ?_, ?_⟩
  · exact ((windowSq_meas (Ω := Unit) (e := fun _ => diffCoef (J n) f (c n))
      (fun _ => measurable_const) (J n) _).comp
      ((measurable_const (a := ())).prodMk measurable_id)).sqrt
  · filter_upwards [hsize.eventually_gt_atTop 0] with n hn
    filter_upwards [slope_split hn f (c n), ae_restrict_mem measurableSet_Ioc] with y h1 hy x _ hxy
    exact h1.trans (add_le_add_right
      (Real.abs_le_sqrt (slope_sq_le_window hn _ (Ioc_subset_Icc_self hy) hxy)) _)
  · -- the square of the integral is at most a multiple of the two squared distances
    have h1 : Tendsto (fun n => ((J n:ℕ):ℝ)^2 * sqDist (nodal (J n) f) f) atTop (𝓝 0) :=
      (nodal_error h.ac h.sq).comp hsize
    have h2 := ((hc.pow 2).const_mul 480).add (h1.const_mul 1920)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
    have h3 := h2.sqrt
    rw [Real.sqrt_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun n =>
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun x =>
        le_min zero_le_one (hW0 n x)) ?_ h3
    filter_upwards [hJ, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
    have hTi : (n:ℝ)^(-(1/3):ℝ) = ((n:ℝ)^(1/3:ℝ))⁻¹ := Real.rpow_neg hn'.le _
    refine Real.le_sqrt_of_sq_le ?_
    simp only [W, hTi]
    refine (clip_window_bound hfc hT hn.1 hn.2 (c n)).trans ?_
    rw [mul_pow, Real.sq_sqrt (sqDist_nonneg _ _)]
    have h4 : ((n:ℝ)^(1/3:ℝ))^2 ≤ 4*(J n:ℝ)^2 := by nlinarith [hn.1]
    have := mul_le_mul_of_nonneg_right h4 (sqDist_nonneg (nodal (J n) f) f)
    linarith

/-- **The cross-validated spline**, for every rule s that selects a candidate. On almost every
sequence along which n^{1/3}‖g_n - f‖ tends to zero, the histograms fitted to the spline have the
count and the contents of the best partition. -/
theorem cvSpline_ae (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0))
    (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) :
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ =>
        (n:ℝ)^(1/3:ℝ) * √(sqDist (cvSpline n (s n) (first n ω)) f)) atTop (𝓝 0) →
      ∀ B : ℕ → Bins, (∀ᶠ n in atTop,
        PilotNear (cvSpline n (s n) (first n ω)) (first n ω) (B n) (τ n)) →
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) ∧
      Tendsto (fun n => ∑' k : ℕ, |(sizeCount (first n ω) (B n) (k+1) : ℝ) /
        occupied (first n ω) (B n) - borelMass (k+1)|) atTop (𝓝 0) := by
  have h0 (n : ℕ) (x : ℝ) : 0 ≤ splineErr f (fun n => 2^top n) n x := abs_nonneg _
  have h1 := splineErr_int h fun n => 2^top n
  have h2 := splineErr_lim h top_range
  filter_upwards [pilot_count_ae h hτ h0 h1 h2, pilot_contents_ae h hne hτ h0 h1 h2]
    with ω h3 h4 hc B hB
  have h5 := spline_pathClose h top_range (c := fun n i =>
    linPilot (cand n (s n (first n ω))) (first n ω) ((i:ℝ)/(2^top n : ℕ))) hc
  exact ⟨h3 _ B h5 hB, h4 _ B h5 hB⟩

end OracleCount.AlmostSure
