module

public import Rigid.HardChain
import CountClt.PiecesClass
import Mathlib.Tactic

/-!
# Cuts at fixed places

`fixed_cut`: for large n each fixed interval in [0,1] contains a knot of all marked minimizers, up
to a probability smaller than any power of n. The interval has a part on which g' is not zero, and
there `exists_row` gives a cut. `Arcs.regular`: the class has the regularity that the tools on cuts
and envelopes ask for.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount OracleCount.CLT
  OracleCount.GeneralPilot OracleCount.AlmostSure
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace Rigid

variable {g G G' : ℝ → ℝ} {n : ℕ} {p q m M : ℝ}

theorem Arcs.regular (h : Arcs g) (hg : Continuous g) : Regular g := by
  obtain ⟨g', hc, hd⟩ := h.smooth
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  have hL {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : ‖g y - g x‖ ≤ K*‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hK (convex_Icc 0 1) hx hy
  refine ⟨hg, h1_of_lip h.pos (K := ⟨K, hK0⟩) ?_ h.mass, h.pos, K, fun x y hx hxy hy => ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact hL hy hx
  · have h1 := hL (x := x) (y := y) ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at h1

/-- Bounds for the slope from bounds for the derivative. -/
theorem slope_bounds (hd : ∀ x ∈ Icc p q, HasDerivWithinAt G (G' x) (Icc p q) x)
    (hm : ∀ x ∈ Icc p q, m ≤ G' x) (hM : ∀ x ∈ Icc p q, G' x ≤ M) {x y : ℝ} (hx : p ≤ x)
    (hxy : x ≤ y) (hy : y ≤ q) : m*(y-x) ≤ G y - G x ∧ G y - G x ≤ M*(y-x) := by
  have key {H H' : ℝ → ℝ} (h1 : ∀ x ∈ Icc p q, HasDerivWithinAt H (H' x) (Icc p q) x)
      (h2 : ∀ x ∈ Icc p q, 0 ≤ H' x) : H x ≤ H y :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q)
      (fun x hx => (h1 x hx).continuousWithinAt)
      (fun x hx => (h1 x (interior_subset hx)).mono interior_subset)
      (fun x hx => h2 x (interior_subset hx)) ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  have hl (c x : ℝ) : HasDerivWithinAt (fun x : ℝ => c*x) c (Icc p q) x := by
    simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt
  have h1 := key (H := fun x => G x - m*x) (H' := fun x => G' x - m)
    (fun x hx => (hd x hx).sub (hl m x)) fun x hx => sub_nonneg.mpr (hm x hx)
  have h2 := key (H := fun x => M*x - G x) (H' := fun x => M - G' x)
    (fun x hx => (hl M x).sub (hd x hx)) fun x hx => sub_nonneg.mpr (hM x hx)
  constructor <;> linarith

/-- A function with a derivative between m and M is steep. -/
theorem up_of_deriv {Λ : ℝ} (hd : ∀ x ∈ Icc p q, HasDerivWithinAt G (G' x) (Icc p q) x)
    (hm : ∀ x ∈ Icc p q, 1/Λ ≤ G' x) (hM : ∀ x ∈ Icc p q, G' x ≤ Λ) : UpOn Λ G p q := by
  intro x y hx hxy hy
  obtain ⟨h1, h2⟩ := slope_bounds hd hm hM hx hxy hy
  exact ⟨by rwa [div_eq_mul_one_div, mul_comm], h2⟩

/-- Every interval has a steep part. -/
theorem Arcs.exists_steep (h : Arcs g) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    ∃ p' q' Λ, p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧ 1 ≤ Λ ∧ SteepOn Λ g p' q' := by
  obtain ⟨g', hc, hd⟩ := h.smooth
  obtain ⟨Z, -, hZ⟩ := h.crit
  obtain ⟨y, hy, hyZ⟩ := (Ioo_infinite hpq).exists_notMem_finset Z
  obtain ⟨ϑ, hϑ, hoff⟩ := exists_off hyZ
  -- a part without critical points
  obtain ⟨p₁, q₁, h1, h2, h3, h4⟩ : ∃ p₁ q₁, p ≤ p₁ ∧ p₁ < q₁ ∧ q₁ ≤ q ∧
      ∀ z ∈ Z, z ∉ Ioo p₁ q₁ := by
    refine ⟨max p (y-ϑ/2), min q (y+ϑ/2), le_max_left _ _, ?_, min_le_left _ _, fun z hz hz' => ?_⟩
    · exact max_lt (lt_min hpq (by linarith [hy.1])) (lt_min (by linarith [hy.2]) (by linarith))
    · have h5 := hoff z hz
      have h6 := (le_max_right p (y-ϑ/2)).trans_lt hz'.1
      have h7 := hz'.2.trans_le (min_le_right q (y+ϑ/2))
      have h8 : |y - z| < ϑ := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  have hsub : Icc p₁ q₁ ⊆ Icc 0 1 := Icc_subset_Icc (hp.trans h1) (h3.trans hq)
  -- a point with a slope
  obtain ⟨x₀, hx₀, h5⟩ : ∃ x₀ ∈ Icc p₁ q₁, g' x₀ ≠ 0 := by
    by_contra! h0
    have h5 := slope_bounds (m := 0) (M := 0) (fun x hx => (hd x (hsub hx)).mono hsub)
      (fun x hx => (h0 x hx).ge) (fun x hx => (h0 x hx).le) le_rfl h2.le le_rfl
    have h6 : p₁ ∈ Icc p₁ q₁ := ⟨le_rfl, h2.le⟩
    have h7 : q₁ ∈ Icc p₁ q₁ := ⟨h2.le, le_rfl⟩
    rcases hZ p₁ q₁ (hp.trans h1) h2 (h3.trans hq) h4 with h8 | h8
    · linarith [h8 h6 h7 h2]
    · linarith [h8 h6 h7 h2]
  have ha : 0 < |g' x₀| := abs_pos.mpr h5
  obtain ⟨η, hη, hnear⟩ := Metric.continuousOn_iff.mp hc x₀ (hsub hx₀) (|g' x₀|/2) (by positivity)
  set a := max p₁ (x₀-η/2)
  set b := min q₁ (x₀+η/2)
  have hab : a < b := by
    refine max_lt (lt_min h2 (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
  have a1 : p₁ ≤ a := le_max_left _ _
  have b1 : b ≤ q₁ := min_le_left _ _
  have hsub' : Icc a b ⊆ Icc 0 1 := (Icc_subset_Icc a1 b1).trans hsub
  have hval (x : ℝ) (hx : x ∈ Icc a b) : |g' x - g' x₀| ≤ |g' x₀|/2 := by
    have h6 := (le_max_right p₁ (x₀-η/2)).trans hx.1
    have h7 := hx.2.trans (min_le_right q₁ (x₀+η/2))
    have h8 := hnear x (hsub' hx) (by
      rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [Real.dist_eq] at h8
    exact h8.le
  set Λ := max 1 (max (2*|g' x₀|) (2/|g' x₀|))
  have hΛ : 1 ≤ Λ := le_max_left _ _
  have k1 : 2*|g' x₀| ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have k2 : 1/Λ ≤ |g' x₀|/2 := by
    have : 2/|g' x₀| ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
    calc 1/Λ ≤ 1/(2/|g' x₀|) := one_div_le_one_div_of_le (by positivity) this
      _ = _ := by field_simp
  refine ⟨a, b, Λ, h1.trans a1, hab, b1.trans h3, hΛ, ?_⟩
  have hd' (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt g (g' x) (Icc a b) x :=
    (hd x (hsub' hx)).mono hsub'
  rcases lt_or_gt_of_ne h5 with h6 | h6
  · rw [abs_of_neg h6] at hval k1 k2
    refine .inr (up_of_deriv (G' := fun x => -g' x) (fun x hx => (hd' x hx).neg)
      (fun x hx => ?_) fun x hx => ?_)
    · have := abs_le.mp (hval x hx); linarith [this.2]
    · have := abs_le.mp (hval x hx); linarith [this.1]
  · rw [abs_of_pos h6] at hval k1 k2
    refine .inl (up_of_deriv hd' (fun x hx => ?_) fun x hx => ?_)
    · have := abs_le.mp (hval x hx); linarith [this.1]
    · have := abs_le.mp (hval x hx); linarith [this.2]

/-- Bins that meet the middle of a steep interval have a steep part. -/
theorem kinked_middle {Λ : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (h : SteepOn Λ g p q) :
    KinkedAt g ((q-p)/3) Λ (Icc (p + (q-p)/3) (q - (q-p)/3)) := by
  intro l r hl hlr hr ⟨x, hx, hlx, hxr⟩
  refine ⟨max l p, min r q, le_max_left _ _, min_le_left _ _, ?_,
    h.sub (le_max_right _ _) (min_le_right _ _)⟩
  have h1 : (q-p)/3*(r-l) ≤ (q-p)/3 := mul_le_of_le_one_right (by linarith) (by linarith)
  have h2 : (q-p)/3*(r-l) ≤ r-l := mul_le_of_le_one_left (by linarith) (by linarith)
  obtain ⟨h3, h4⟩ := hx
  rcases le_total l p with h5 | h5 <;> rcases le_total r q with h6 | h6
  · rw [max_eq_right h5, min_eq_left h6]; linarith
  · rw [max_eq_right h5, min_eq_right h6]; linarith
  · rw [max_eq_left h5, min_eq_left h6]; linarith
  · rw [max_eq_left h5, min_eq_right h6]; linarith

/-- **A fixed interval contains a knot of all minimizers.** -/
theorem fixed_cut (h : Arcs g) (hg : Continuous g) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (poissonSample (densLaw g) n).real
      {w | ¬ ∃ τ ∈ Ioo p q, AllHave g n 0 1 w τ} ≤ ((n:ℝ)^k)⁻¹ := by
  have hr := h.regular hg
  have := hr.h1.prob
  obtain ⟨a, b, Λ, h1, h2, h3, hΛ, hs⟩ := h.exists_steep hp hpq hq
  have hK := kinked_middle (hp.trans h1) h2 (h3.trans hq) hs
  obtain ⟨lo, hi, S, hB⟩ := exists_bounds hr.cont hr.pos hr.lip
  have hhi : 0 < hi := hB.lo_pos.trans_le ((hB.low 0 (by simp)).trans (hB.high 0 (by simp)))
  have hl : 0 < (b-a)/3 := by linarith
  obtain ⟨β, C, c, hβ, hC, hc, hrow⟩ := exists_row (S := S) hB.lo_pos hhi hl hΛ
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hrow, hT.eventually_ge_atTop (β/((b-a)/3)), eventually_ge_atTop 1,
    exp_small C hc hl (show (0:ℝ) < 1/3 by norm_num) k] with n hrow h4 hn hexp
  rw [div_le_iff₀ hl] at h4
  have e : b - (b-a)/3 - (a + (b-a)/3) = (b-a)/3 := by ring
  have h5 := hrow g _ hB hg hr.h1 hK (poissonSample (densLaw g) n) id (hasCounts_id _ n)
    (a + (b-a)/3) (b - (b-a)/3) (by linarith) (by linarith) subset_rfl (by rwa [e])
  rw [e] at h5
  refine (measureReal_mono fun w hw => ?_).trans (h5.trans (le_trans ?_ hexp))
  · rintro ⟨τ, hτ⟩
    exact hw ⟨τ, ⟨by linarith [hτ.1.1], by linarith [hτ.1.2]⟩,
      hτ.2 0 1 le_rfl (by linarith) (by linarith) le_rfl⟩
  · rw [mul_comm ((n:ℝ)^(1/3:ℝ))]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    gcongr
    exact le_mul_of_one_le_left (Real.exp_pos _).le hn1

end Rigid
