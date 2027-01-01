module

public import VarRough.CutProb
public import VarRough.SparseRun
import Mathlib.Tactic

/-! # The probability of a cut near a point with a derivative

Let f be a density in H¹ that has a derivative a ≠ 0 at x, with f x > 0. Almost every point where f
is not flat is such a point. For large n all blocks within a fixed number of units of x are good
(`goodBlock_near`). So a row of k blocks around x has no cut with probability at most C exp(-c√k)
(`cut_near_point`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot OracleCount.AlmostSure SharpRisk OracleCount.CLT

variable {f : ℝ → ℝ} {x a : ℝ}

/-- The distance at which f is close to its tangent at x, with error η. -/
theorem exists_tangent (hd : HasDerivAt f a x) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ ∀ z, |z-x| ≤ h → |f z - f x - a*(z-x)| ≤ η*|z-x| := by
  have h1 := (hasDerivAt_iff_isLittleO.mp hd).def hη
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨r/2, by positivity, fun z hz => ?_⟩
  have h3 := h2 (y := z) (by rw [Real.dist_eq]; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm] at h3
  exact h3

/-- **Blocks near x are good.** R is the distance from x in units. -/
theorem goodBlock_near (hf : Continuous f) (hd : HasDerivAt f a x) (ha : a ≠ 0) (hfx : 0 < f x)
    {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R) : ∃ h : ℝ, 0 < h ∧ ∀ᶠ n : ℕ in atTop, ∀ c d : ℝ,
      (∀ y ∈ Icc c d, (n:ℝ)^(1/3:ℝ)*|y-x| ≤ R) →
      GoodBlock f (f x/2) (2*f x) |a| |a| h η n c d := by
  obtain ⟨h, hh, htan⟩ := exists_tangent hd (η := η/(2*R+1)) (by positivity)
  have hcont : ∀ᶠ y in 𝓝 x, f x/2 < f y ∧ f y < 2*f x :=
    (hf.continuousAt.eventually_const_lt (by linarith)).and
      (hf.continuousAt.eventually_lt_const (by linarith))
  obtain ⟨r, hr, hcont⟩ := Metric.eventually_nhds_iff.mp hcont
  refine ⟨h/2, by positivity, ?_⟩
  have hTlim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hTlim.eventually_gt_atTop (R/r), hTlim.eventually_ge_atTop (2*R/h),
    hTlim.eventually_gt_atTop 0] with n h1 h2 hT c d hcd
  set T := (n:ℝ)^(1/3:ℝ)
  rw [div_lt_iff₀ hr] at h1
  rw [div_le_iff₀ hh] at h2
  have near y (hy : y ∈ Icc c d) : |y-x| ≤ R/T := by
    rw [le_div_iff₀ hT, mul_comm]; exact hcd y hy
  have hRr : R/T < r := by rw [div_lt_iff₀ hT]; linarith
  have hRh : R/T ≤ h/2 := by rw [div_le_iff₀ hT]; linarith
  have hloc y (hy : y ∈ Icc c d) := hcont (y := y) (by
    rw [Real.dist_eq]; exact (near y hy).trans_lt hRr)
  refine ⟨fun y hy => (hloc y hy).1.le, fun y hy => (hloc y hy).2.le, a, le_rfl, le_rfl,
    fun y hy z _ hzy => ?_⟩
  have e1 := near y hy
  have e2 : |z-x| ≤ |z-y| + R/T := by
    calc |z-x| = |(z-y)+(y-x)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have t1 := htan z (by linarith)
  have t2 := htan y (by linarith)
  have e3 : |f z - f y - a*(z-y)| ≤ η/(2*R+1)*(|z-y| + 2*(R/T)) := by
    calc |f z - f y - a*(z-y)| = |(f z - f x - a*(z-x)) - (f y - f x - a*(y-x))| := by ring_nf
      _ ≤ η/(2*R+1)*|z-x| + η/(2*R+1)*|y-x| := (abs_sub _ _).trans (add_le_add t1 t2)
      _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine e3.trans ?_
  have p := abs_nonneg (z-y)
  have pT : 0 < 1/T := by positivity
  have e4 : |z-y| + 2*(R/T) ≤ (2*R+1)*(|z-y| + 1/T) := by
    have : 2*(R/T) = 2*R*(1/T) := by ring
    rw [this]; nlinarith [mul_nonneg hR p]
  calc _ ≤ η/(2*R+1)*((2*R+1)*(|z-y| + 1/T)) := by gcongr
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- **The probability of a cut near x.** -/
theorem cut_near_point (h : H1Density f) (hf : Continuous f) (hd : HasDerivAt f a x) (ha : a ≠ 0)
    (hfx : 0 < f x) : ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ y : ℕ → ℝ, (∀ j < k, IsBlock n b (y j) (y (j+1))) → x ∈ Icc (y 0) (y k) →
      (poissonSample (densLaw f) n).real
        {w | ∀ j < k, ∀ τ, ¬ Splits f n w (y j) (y (j+1)) τ} ≤ C*Real.exp (-(c*√k)) := by
  have := h.prob
  obtain ⟨B₀, hB₀, hrun⟩ := mostly_run h
  have ha' : 0 < |a| := abs_pos.mpr ha
  obtain ⟨b, p, η, G, τ, hb, hp, hη, hcut⟩ := near_cutter (lo := f x/2) (hi := 2*f x) (k₀ := |a|)
    (K₀ := |a|) (B := B₀) (by positivity) (by linarith) ha' le_rfl hB₀
  obtain ⟨C, c, hC, hc, hrun⟩ := hrun 0 b (min p 1) le_rfl hb (by positivity) (min_le_right _ _)
  refine ⟨b, C, c, hb, hC, hc, fun k => ?_⟩
  obtain ⟨r, hr, hgood⟩ := goodBlock_near hf hd ha hfx (η := η) (R := 2*b*k) hη (by positivity)
  filter_upwards [hgood, hcut r hr, eventually_gt_atTop 0] with n hgood hcut hn y hy hx
  have hK := hcut f hf h
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have hlen := (row_length hy (Nat.zero_le k) le_rfl).2
  have hg j (hj : j < k) : GoodBlock f (f x/2) (2*f x) |a| |a| r η n (y j) (y (j+1)) := by
    refine hgood _ _ fun z hz => ?_
    have h1 := (row_mono hy hb (Nat.zero_le j) hj.le).trans hz.1
    have h2 := hz.2.trans (row_mono hy hb hj le_rfl)
    have h3 : |z-x| ≤ y k - y 0 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine (mul_le_mul_of_nonneg_left h3 hT).trans (hlen.trans (le_of_eq ?_))
    push_cast; ring
  have hself : densLaw f ≤ 2 • densLaw f := by
    rw [two_smul]; exact Measure.le_add_right le_rfl
  have hid : HasCounts (poissonSample (densLaw f) n) id (densLaw f) n :=
    ⟨measurable_id'' (countField_le _), fun E _ => rfl⟩
  refine (measureReal_mono ?_).trans (hrun n hn (G f n) k y ∅ (by simp) hy
    (fun j hj _ => hK.event _ _ (hy j hj) (hg j hj))
    (fun j hj _ => (min_le_left _ _).trans (hK.likely _ _ (hy j hj) (hg j hj)))
    (densLaw f) hself (fun x _ => by simp) _ id id hid hid (fun _ _ _ _ => rfl))
  intro w hw j hj _ hG
  exact hw j hj _ (hK.cut _ _ (hy j hj) (hg j hj) w hG.1 hG.2.1)

end OracleCount.VarRough
