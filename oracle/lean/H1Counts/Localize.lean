module

public import H1Counts.Inject
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! A Lebesgue point of f' where f is positive and f' is nonzero, and the weak
type bound for the set where averages of |f'-a| are large. -/

open MeasureTheory Set Real Metric
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {a A B : ℝ}

/-- A point where f is positive and f' has a nonzero Lebesgue value. -/
structure H1Counts.Good (f g : ℝ → ℝ) (x : ℝ) : Prop where
  mem : x ∈ Ioo (0:ℝ) 1
  pos : 0 < f x
  slope : g x ≠ 0
  first : HasDerivAt (fun y => ∫ t in (0:ℝ)..y, g t) (g x) x
  second : HasDerivAt (fun y => ∫ t in (0:ℝ)..y, g t ^ 2) (g x ^ 2) x

open H1Counts (Good)

theorem Dens.exists_good (h : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ x, Good f g x := by
  have h1 := (h.int 0 1).ae_hasDerivAt_integral
  have h2 := (h.sq 0 1).ae_hasDerivAt_integral
  by_contra! hno
  have hf (x : ℝ) : f x = f 0 + ∫ t in (0:ℝ)..x, g t := by rw [← h.ftc]; ring
  have hfac : AbsolutelyContinuousOnInterval f 0 1 := by
    have h3 := (h.int 0 1).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have h4 : f = fun x => f 0 + ∫ t in (0:ℝ)..x, g t := funext hf
    rw [h4]
    exact (contDiff_const (c := f 0) (n := 1)).contDiffOn.absolutelyContinuousOnInterval.fun_add h3
  have hzero : ∀ᵐ x, x ∈ uIcc (0:ℝ) 1 → HasDerivAt (fun x => f x * f x) 0 x := by
    filter_upwards [h1, h2, Measure.ae_ne volume (0:ℝ), Measure.ae_ne volume (1:ℝ)] with x h1 h2 h3 h4 hx
    have hd1 := h1 hx 0 (by simp)
    have hd2 := h2 hx 0 (by simp)
    rw [uIcc_of_le zero_le_one] at hx
    have hd : HasDerivAt f (g x) x := by
      have := hd1.const_add (f 0)
      rwa [← funext hf] at this
    have hprod : f x * g x = 0 := by
      by_contra hp
      obtain ⟨p1, p2⟩ := mul_ne_zero_iff.mp hp
      exact hno x ⟨⟨hx.1.lt_of_ne h3.symm, hx.2.lt_of_ne h4⟩, (h.nonneg x).lt_of_ne p1.symm, p2, hd1, hd2⟩
    have := hd.fun_mul hd
    convert this using 1
    linarith
  obtain ⟨C, hC⟩ := (hfac.fun_mul hfac).const_of_ae_hasDerivAt_zero hzero
  rw [uIcc_of_le zero_le_one] at hC
  have hconst : ∀ x ∈ Icc (0:ℝ) 1, f x = √C := fun x hx => by
    rw [← hC x hx, Real.sqrt_mul_self (h.nonneg x)]
  have hm := h.mass
  rw [intervalIntegral.integral_congr (g := fun _ => √C) (fun x hx => hconst x
    (by rwa [uIcc_of_le zero_le_one] at hx))] at hm
  simp at hm
  obtain ⟨x, hx, hx1⟩ := hne
  exact hx1 (by rw [hconst x hx]; simpa using hm)

theorem deriv_bound {F : ℝ → ℝ} {c x : ℝ} (h : HasDerivAt F c x) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ A B, A ≤ x → x ≤ B → x-δ < A → B < x+δ → |F B - F A - c*(B-A)| ≤ θ*(B-A) := by
  have h1 := (hasDerivAt_iff_isLittleO.mp h).def hθ
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨δ, hδ, fun A B hA hB hA' hB' => ?_⟩
  have h3 := h2 (y := A) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h4 := h2 (y := B) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  simp only [smul_eq_mul, Real.norm_eq_abs] at h3 h4
  rw [abs_of_nonpos (by linarith : A-x ≤ 0)] at h3
  rw [abs_of_nonneg (by linarith : 0 ≤ B-x)] at h4
  have h5 := abs_sub (F B - F x - (B-x)*c) (F A - F x - (A-x)*c)
  have : F B - F A - c*(B-A) = (F B - F x - (B-x)*c) - (F A - F x - (A-x)*c) := by ring
  rw [this]; linarith

theorem H1Counts.Good.mean {x : ℝ} (hg : Good f g x) (h : Dens f g) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ A B, A ≤ x → x ≤ B → x-δ < A → B < x+δ →
      (∫ t in A..B, (g t - g x)^2) ≤ θ*(B-A) := by
  set a := g x with ha
  obtain ⟨δ₁, h1, h1'⟩ := deriv_bound hg.first (show 0 < θ/2/(2*|a|+1) by positivity)
  obtain ⟨δ₂, h2, h2'⟩ := deriv_bound hg.second (half_pos hθ)
  refine ⟨min δ₁ δ₂, lt_min h1 h2, fun A B hA hB hA' hB' => ?_⟩
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  have b1 := h1' A B hA hB (by linarith) (by linarith)
  have b2 := h2' A B hA hB (by linarith) (by linarith)
  simp only [intervalIntegral.integral_interval_sub_left (h.int _ _) (h.int _ _)] at b1
  simp only [intervalIntegral.integral_interval_sub_left (h.sq _ _) (h.sq _ _)] at b2
  rw [← ha] at b1 b2
  have e : (∫ t in A..B, (g t - a)^2) =
      (∫ t in A..B, g t ^ 2) - 2*a*(∫ t in A..B, g t) + a^2*(B-A) := by
    have : (fun t => (g t - a)^2) = fun t => g t ^ 2 - 2*a*g t + a^2 := by ext t; ring
    rw [this, intervalIntegral.integral_add ((h.sq _ _).sub ((h.int _ _).const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (h.sq _ _) ((h.int _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  set I := ∫ t in A..B, g t
  set J := ∫ t in A..B, g t ^ 2
  have hAB : 0 ≤ B-A := by linarith
  have e2 : J - 2*a*I + a^2*(B-A) = (J - a^2*(B-A)) - 2*a*(I - a*(B-A)) := by ring
  rw [e, e2]
  have b3 : |2*a*(I - a*(B-A))| ≤ θ/2*(B-A) := by
    rw [abs_mul, abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left b1 (by positivity)).trans ?_
    have : 2*|a| * (θ/2/(2*|a|+1)*(B-A)) = (2*|a|/(2*|a|+1))*(θ/2*(B-A)) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  linarith [(abs_le.mp b2).2, (abs_le.mp b3).1]

/-- A measurable set of small measure outside of which f' is close to a at all
scales inside [A,B]. This is the weak type bound for the maximal function. -/
theorem Dens.exists_calm (h : Dens f g) (ha : a ≠ 0) (hAB : A ≤ B) :
    ∃ O, MeasurableSet O ∧ Calm g a A B O ∧
      volume O ≤ ENNReal.ofReal (32/|a| * ∫ x in A..B, |g x - a|) := by
  have ha' := abs_pos.mpr ha
  let t : Set (ℝ × ℝ) := {p | A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B ∧
    |a|/8*(p.2-p.1) < ∫ x in p.1..p.2, |g x - a|}
  let c (p : ℝ × ℝ) := (p.1+p.2)/2
  let r (p : ℝ × ℝ) := (p.2-p.1)/2
  have hball (p : ℝ × ℝ) : closedBall (c p) (r p) = Icc p.1 p.2 := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> simp only [c, r] <;> ring
  obtain ⟨u, hut, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    t c r ((B-A)/2) (fun p hp => by have := hp.1; have := hp.2.2.1; simp only [r]; linarith)
    4 (by norm_num)
  simp only [hball] at hud hcov
  have hcount : u.Countable := hud.countable_of_nonempty_interior fun p hp => by
    rw [interior_Icc]; exact nonempty_Ioo.mpr (hut hp).2.1
  let U := ⋃ p ∈ t, Icc p.1 p.2
  let φ := fun x => ENNReal.ofReal |g x - a|
  have hint (p : ℝ × ℝ) (hp : p.1 ≤ p.2) :
      ∫⁻ x in Icc p.1 p.2, φ x = ENNReal.ofReal (∫ x in p.1..p.2, |g x - a|) := by
    rw [intervalIntegral.integral_of_le hp, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp (h.dev_int a p.1 p.2).1
    · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
  have hU : volume U ≤ ENNReal.ofReal (32/|a| * ∫ x in A..B, |g x - a|) := by
    calc volume U ≤ volume (⋃ p ∈ u, closedBall (c p) (4*r p)) := by
          refine measure_mono (iUnion₂_subset fun p hp => ?_)
          obtain ⟨q, hq, hs⟩ := hcov p hp
          exact hs.trans (subset_biUnion_of_mem (u := fun p => closedBall (c p) (4*r p)) hq)
      _ ≤ ∑' p : u, volume (closedBall (c p) (4*r p)) := measure_biUnion_le _ hcount _
      _ ≤ ∑' p : u, ENNReal.ofReal (32/|a|) * ∫⁻ x in Icc p.val.1 p.val.2, φ x := by
          refine tsum_le_tsum fun p => ?_
          obtain ⟨h1, h2, h3, h4⟩ := hut p.2
          rw [Real.volume_closedBall, hint _ h2.le, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 := mul_le_mul_of_nonneg_left h4.le (show 0 ≤ 32/|a| by positivity)
          refine le_trans (le_of_eq ?_) h5
          simp only [r]; field_simp; norm_num
      _ = ENNReal.ofReal (32/|a|) * ∫⁻ x in ⋃ p ∈ u, Icc p.1 p.2, φ x := by
          rw [ENNReal.tsum_mul_left, lintegral_biUnion hcount (fun _ _ => measurableSet_Icc) hud]
      _ ≤ ENNReal.ofReal (32/|a|) * ∫⁻ x in Icc A B, φ x := by
          gcongr
          exact iUnion₂_subset fun p hp => Icc_subset_Icc (hut hp).1 (hut hp).2.2.1
      _ = _ := by
          have := hint (A,B) hAB
          simp only at this
          rw [this, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨toMeasurable volume U, measurableSet_toMeasurable _ _, ?_, by rwa [measure_toMeasurable]⟩
  intro y hy l r hl hly hyr hr
  rcases (hly.trans hyr).eq_or_lt with rfl | hlr
  · simp
  by_contra! hc
  exact hy (subset_toMeasurable _ _ (mem_iUnion₂.mpr ⟨(l,r), ⟨hl, hlr, hr, hc⟩, hly, hyr⟩))

end OracleCount
