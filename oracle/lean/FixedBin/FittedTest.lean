module

public import FixedBin.BrownianTest
public import FixedBin.LocalScore
import Mathlib.Tactic

/-! Transfer the joint cut and height statistic to the envelope of a Brownian
test on a compact window. See oracle/note/fixed-bin/README.md,
“Different orders at the winning cut”. -/

open Real Set Filter Topology BoundedContinuousFunction
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- A continuous test varies uniformly little near the compact tangent segment.
The fitted statistic may be off this segment. -/
private theorem test_near (g : ℝ × ℝ × ℝ →ᵇ ℝ) (s R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ x : ℝ × ℝ × ℝ, ∀ u : ℝ, |u| ≤ R →
      dist x (tangent s u) ≤ η → g x ≤ g (tangent s u) + ε := by
  have hc : IsCompact (tangent s '' Icc (-R) R) := isCompact_Icc.image (continuous_tangent s)
  have hu : {z : ℝ × ℝ | dist z.1 z.2 < ε} ∈ uniformity ℝ :=
    Metric.mem_uniformity_dist.mpr ⟨ε, he, fun _ _ h => h⟩
  obtain ⟨η, hη, hclose⟩ := Metric.mem_uniformity_dist.mp
    (hc.uniformContinuousAt_of_continuousAt g (fun _ _ => g.continuous.continuousAt) hu)
  refine ⟨η/2, half_pos hη, fun x u h hu' => ?_⟩
  have hd : dist (tangent s u) x < η := by
    rw [dist_comm]
    exact hu'.trans_lt (half_lt_self hη)
  have hd' : dist (g (tangent s u)) (g x) < ε :=
    hclose hd ⟨u, abs_le.mp h, rfl⟩
  rw [Real.dist_eq] at hd'
  linarith [(abs_lt.mp hd').1]

private theorem objective_local {s r R u : ℝ} {W : ℝ≥0 → ℝ} {Y : ℝ → ℝ}
    (hw : Continuous W)
    (hy : ∀ v : ℝ, |v| ≤ R → Y v =
      (W (F s + r*v).toNNReal - W (F s).toNNReal) / √r)
    (hu : |u| < R) : ContinuousAt (objective s Y) u := by
  have hc : Continuous (fun v : ℝ => (W (F s + r*v).toNNReal - W (F s).toNNReal) / √r) :=
    ((hw.comp (continuous_real_toNNReal.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).sub continuous_const).div_const _
  have hY : ContinuousAt Y u := hc.continuousAt.congr_of_eventuallyEq <|
    ((continuous_abs.tendsto u).eventually_lt_const hu).mono fun v hv => hy v hv.le
  unfold objective
  fun_prop

/-- The whole sample and auxiliary path may vary with n. The bound uses only
the score approximation, continuity on the window, and localization of the fit. -/
theorem fitted_upper {s : ℝ} (hs : s = first ∨ s = second)
    {A K a L R δ ε : ℝ} (hA : 0 < A) (hK : 0 < K) (hR : 0 < R)
    (hb : 2 * large a L < R) (hd : 0 < δ) (he : 0 < ε) (g : ℝ × ℝ × ℝ →ᵇ ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : (Fin n → ℝ) → ℝ}, Fits T →
      ∀ {X : Fin n → ℝ} {W : ℝ≥0 → ℝ} {Y : ℝ → ℝ}, Good A K a L X W → Continuous W →
      (∀ u : ℝ, |u| ≤ R → Y u =
        (W (F s + radius n s * u).toNNReal - W (F s).toNNReal) / √(radius n s)) →
      InBand (small a L) (large a L) X (T X) → near (T X) = s →
      g (scaled n s (leftCDF X (T X)) (T X)) ≤ upperTest s g R δ Y + ε := by
  obtain ⟨η,hη,hg⟩ := test_near g s R he
  have hd' : 0 < δ/6 := by positivity
  filter_upwards [eventually_ge_atTop 1, local_trial hs hR, eventually_radius hd' L he s,
    local_score hs hA hK hR (lt_min hη hd')] with n hn htrial htol hscore
  intro T hT X W Y hgood hw hy hband hnear
  obtain ⟨ht,hfit⟩ := hT.2 X
  have hr : 0 < radius n s := scale_pos hn _
  let u := (F (T X) - F s)/radius n s
  have heq : F (T X) - F s = radius n s * u := (mul_div_cancel₀ _ hr.ne').symm
  have hu : |u| < R := by
    unfold u
    rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    have h := hband.1.2
    rw [cutError, hnear] at h
    have hf := (F_sub_bounds (cuts_unit (center_mem hs)) (cuts_unit ht)).2
    linarith only [h, hf, abs_nonneg (T X-s), mul_lt_mul_of_pos_right hb hr]
  have hlocal (t : ℝ) (ht' : t ∈ cuts) (v : ℝ) (hv : |v| ≤ R)
      (hf : F t - F s = radius n s * v) :
      |(J X t - noise W s) / √(radius n s) - objective s Y v| ≤ δ/6 ∧
      dist (scaled n s (leftCDF X t) t) (tangent s v) ≤ η := by
    unfold objective
    rw [hy v hv, show F s + radius n s * v = F t by linarith only [hf]]
    obtain ⟨hz,hx⟩ := hscore hgood t ht' v hv hf
    exact ⟨hz.trans (min_le_right _ _), hx.trans (min_le_left _ _)⟩
  obtain ⟨hzu,hxu⟩ := hlocal _ ht _ hu.le heq
  refine (hg _ _ hu.le hxu).trans (add_le_add_left ?_ ε)
  refine le_envelope (g := fun v => g (tangent s v))
    (fun v => g.norm_coe_le_norm _) (g.continuous.comp (continuous_tangent s))
    hu (objective_local hw hy hu) hd ?_
  intro v hv
  obtain ⟨t, ht', hf⟩ := htrial v hv.le
  have hzv := (hlocal _ ht' v hv.le hf).1
  have hcomp : (J X t - noise W s) / √(radius n s) ≤
      (J X (T X) - noise W s) / √(radius n s) + δ/6 := by
    have hpos := sqrt_pos.mpr hr
    rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    unfold J
    linarith only [mul_le_mul_of_nonneg_left (hfit t ht') (sqrt_nonneg (n:ℝ)), htol.2.1]
  linarith only [hcomp, (abs_le.mp hzv).1, (abs_le.mp hzu).2]

end OracleCount.FixedBin
