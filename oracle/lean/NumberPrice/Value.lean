import CountCurve.Settle

/-! # A price for a number of bins

`curve θ F p 0` is the limit of the least score plus p per bin. If p maximises curve p 0 - p z, then
the limits of score and loss at k w = z are read off at the price p. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local

/-- The limiting loss at price p per bin, in units of 1/(n w). At a point with height F the noise has
size F, so there the price counts as p/F. -/
def lossAt (θ F : ℝ → ℝ) (p : ℝ) : ℝ := ∫ y in (0:ℝ)..1, F y * lossConstant (θ y) (p / F y)

/-- p is a price for z. -/
def IsPrice (θ F : ℝ → ℝ) (z p : ℝ) : Prop := ∀ s, curve θ F s 0 - s*z ≤ curve θ F p 0 - p*z

theorem comb_le {a b s t : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : |s*a + t*b| ≤ 1/2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have := mul_le_mul_of_nonneg_left ha hs
  have := mul_le_mul_of_nonneg_left hb ht
  linarith

theorem H_conc (x p r : ℝ) {a b s t : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : s*H x p a + t*H x r b ≤ H x (s*p + t*r) (s*a + t*b) := by
  have hab := comb_le ha hb hs ht hst
  refine le_of_tendsto_of_tendsto' (((mean_limit_signed x p ha).const_mul s).add
    ((mean_limit_signed x r hb).const_mul t)) (mean_limit_signed x (s*p + t*r) hab) fun n => ?_
  have h := integral_mono (((value_int_signed x p ha n).const_mul s).add
    ((value_int_signed x r hb n).const_mul t)) (value_int_signed x (s*p + t*r) hab n) fun W => by
      simpa only [Pi.add_apply] using value_concave x p r a b n W hs ht hst
  simp only [Pi.add_apply] at h
  rw [integral_add ((value_int_signed x p ha n).const_mul s) ((value_int_signed x r hb n).const_mul t),
    integral_const_mul, integral_const_mul] at h
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

/-- The part of `Dual` that compares with the curve itself: S is close to the largest value of the curve
less s z over the prices s up to p₀, and D is close to its slope in the weight of the loss there. -/
def Touch (θ F : ℝ → ℝ) (D S : ℝ → ℝ) (p₀ ε : ℝ) : Prop := ∃ J : ℕ, 0 < J ∧
  ∀ z, |z| ≤ 1 → ∃ p q, 0 < q ∧ q ≤ 1/8 ∧ S z = curveAt θ F p 0 J - p*z ∧
    D z = (curveAt θ F p q J - curveAt θ F p 0 J)/q ∧
    q ≤ ε ∧ (∀ s, |s| ≤ p₀ → curve θ F s 0 - s*z ≤ S z + ε*q) ∧
    curveAt θ F p 0 J ≤ curve θ F p 0 + ε*q ∧ curveAt θ F p q J ≤ curve θ F p q + ε*q ∧
    2*curve θ F p 0 - curve θ F p q - curve θ F p (-q) ≤ ε*q

theorem Dual.touch {θ F D S : ℝ → ℝ} {L : ℕ} {p₀ p₁ ε ε' : ℝ} (H : Dual θ F D S L p₁ ε) (hp : p₀ ≤ p₁)
    (h : ε ≤ ε') : Touch θ F D S p₀ ε' := by
  obtain ⟨J, hJ, -, H⟩ := H
  refine ⟨J, hJ, fun z hz => ?_⟩
  obtain ⟨p, q, q0, q1, a1, a2, -, a4, a5, a6, a7, a8⟩ := H z hz
  have e : ε*q ≤ ε'*q := by gcongr
  exact ⟨p, q, q0, q1, a1, a2, a4.trans h, fun s hs => (a5 s (hs.trans hp)).trans (by linarith),
    a6.trans (by linarith), a7.trans (by linarith), a8.trans e⟩

theorem Touch.mono {θ F D S : ℝ → ℝ} {p₀ p₁ ε : ℝ} (H : Touch θ F D S p₁ ε) (hp : p₀ ≤ p₁) :
    Touch θ F D S p₀ ε := by
  obtain ⟨J, hJ, H⟩ := H
  refine ⟨J, hJ, fun z hz => ?_⟩
  obtain ⟨p, q, q0, q1, a1, a2, a4, a5, a6⟩ := H z hz
  exact ⟨p, q, q0, q1, a1, a2, a4, fun s hs => a5 s (hs.trans hp), a6⟩

variable {θ F : ℝ → ℝ} {m M Θ p z : ℝ} (P : Profile θ F m M Θ)
include P

/-- The curve minus its price is at most its value for unit bins. -/
theorem Profile.curve_sub_le (p : ℝ) : curve θ F p 0 - p ≤ flat θ F 0 := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have e1 : curve θ F p 0 - p = ∫ y in (0:ℝ)..1, (F y*H (θ y) (p/F y) 0 - p) := by
    rw [intervalIntegral.integral_sub (P.H_int p h0) intervalIntegrable_const]; simp [curve]
  rw [e1]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((P.H_int p h0).sub intervalIntegrable_const) ((P.unit_cont h0).intervalIntegrable _ _)
    fun y _ => ?_
  have hF := P.F_pos y
  have := mul_le_mul_of_nonneg_left (packed_high (θ y) (-(p/F y)) h0) hF.le
  rw [neg_neg] at this
  have e2 : F y*(H (θ y) (p/F y) 0 + -(p/F y)) = F y*H (θ y) (p/F y) 0 - p := by field_simp; ring
  linarith

/-- The curve is concave in price and weight together. -/
theorem curve_conc (p r : ℝ) {a b s t : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : s*curve θ F p a + t*curve θ F r b ≤ curve θ F (s*p + t*r) (s*a + t*b) := by
  have hab := comb_le ha hb hs ht hst
  unfold curve
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((P.H_int p ha).const_mul s) ((P.H_int r hb).const_mul t)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((P.H_int p ha).const_mul s).add ((P.H_int r hb).const_mul t)) (P.H_int _ hab) fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left (H_conc (θ y) (p/F y) (r/F y) ha hb hs ht hst) (P.F_pos y).le
  rw [show s*(p/F y) + t*(r/F y) = (s*p + t*r)/F y by ring] at h
  linarith

theorem curve_mid (p r : ℝ) {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
    curve θ F p a + curve θ F r b ≤ 2*curve θ F ((p+r)/2) ((a+b)/2) := by
  have := curve_conc P p r ha hb (s := 1/2) (t := 1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1/2*p + 1/2*r = (p+r)/2 by ring, show 1/2*a + 1/2*b = (a+b)/2 by ring] at this
  linarith

/-- The slope of the curve in the weight of the loss is the limiting loss. -/
theorem curve_deriv (p : ℝ) : HasDerivAt (fun q => curve θ F p q) (lossAt θ F p) 0 := by
  set B := M*(Θ^2 + 1800*V) + |p|
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume) (a := 0) (b := 1)
    (F := fun q y => F y * H (θ y) (p/F y) q) (x₀ := (0:ℝ)) (s := Metric.ball 0 (1/4))
    (F' := fun y => F y * lossConstant (θ y) (p/F y)) (bound := fun _ => 2*B/(1/4))
    (Metric.ball_mem_nhds _ (by norm_num)) ?_ (P.H_int p (by norm_num)) ?_ ?_ intervalIntegrable_const ?_
  · exact key.2
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < 1/4 by norm_num)] with q hq
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
    exact (P.H_meas p (by linarith)).aestronglyMeasurable
  · have hm : Measurable fun y => F y * lossConstant (θ y) (p/F y) := by
      have hu : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
          mem_Ioi.mpr (by positivity)⟩
        exact tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have hq (n : ℕ) : |1/((n:ℝ)+2)| ≤ 1/2 := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine measurable_of_tendsto_metrizable (f := fun (n:ℕ) y =>
        (1/((n:ℝ)+2))⁻¹*(F y * H (θ y) (p/F y) (1/((n:ℝ)+2)) - F y * H (θ y) (p/F y) 0))
        (fun n => ((P.H_meas p (hq n)).sub (P.H_meas p (by norm_num))).const_mul _) ?_
      refine tendsto_pi_nhds.mpr fun y => ?_
      have := ((brownian_deriv_signed (θ y) (p/F y)).2.const_mul (F y)).tendsto_slope_zero_right.comp hu
      simpa only [Function.comp_def, zero_add, smul_eq_mul] using this
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun y _ => ?_
    have hc : ConcaveOn ℝ (Metric.ball (0:ℝ) (1/2)) fun q => F y * H (θ y) (p/F y) q := by
      refine ⟨convex_ball _ _, fun a ha b hb s t hs ht hst => ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha hb
      have := mul_le_mul_of_nonneg_left (H_concave (θ y) (p/F y) ha.le hb.le hs ht hst) (P.F_pos y).le
      simp only [smul_eq_mul]; linarith
    have := hc.lipschitzOnWith_of_abs_le (ε := 1/4) (M := B) (by norm_num) fun a ha => by
      rw [dist_zero_right, Real.norm_eq_abs] at ha
      exact P.bound p y (H_low _ _ ha.le) (H_high _ _ ha.le)
    have e : (1/2:ℝ) - 1/4 = 1/4 := by norm_num
    rw [e] at this
    have hB : 0 ≤ B := (abs_nonneg _).trans (P.bound p y (H_low (θ y) (p/F y) (q := 0) (by norm_num))
      (H_high _ _ (by norm_num)))
    refine this.weaken ?_
    rw [← NNReal.coe_le_coe]
    simp only [Real.coe_toNNReal', Real.coe_nnabs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · exact ae_of_all _ fun y _ => (brownian_deriv_signed (θ y) (p/F y)).2.const_mul (F y)

/-- **Loss and score at z are those at a price for z.** Here D and S are the functions of `settle_dual`. -/
theorem dual_value (hp : IsPrice θ F z p) (hz : |z| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (D S : ℝ → ℝ) (p₀ e : ℝ), |p| ≤ p₀ → e ≤ η → Touch θ F D S p₀ e →
      |D z - lossAt θ F p| ≤ ε ∧ |S z - (curve θ F p 0 - p*z)| ≤ ε := by
  have h1 := (hasDerivAt_iff_isLittleO.mp (curve_deriv P p)).def (show 0 < ε/4 by positivity)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨min (ε/8) (min 1 (r/2)), by positivity, fun D S p₀ e hp₀ he H => ?_⟩
  obtain ⟨e1, he⟩ := le_min_iff.mp he
  obtain ⟨e2, e3⟩ := le_min_iff.mp he
  obtain ⟨J, hJ, H⟩ := H
  obtain ⟨p', q, q0, q1, hS, hD, qe, a1, a2, a3, a4⟩ := H z hz
  have hq : |q| ≤ 1/2 := by rw [abs_of_pos q0]; linarith
  have hq' : |-q| ≤ 1/2 := by rwa [abs_neg]
  have b1 := a1 p hp₀
  have b2 := hp p'
  have b3 := P.curve_le_at p' hq hJ
  have near : ∀ t, |t| = q → |curve θ F p t - curve θ F p 0 - t*lossAt θ F p| ≤ ε/4*q := fun t ht => by
    have := hb (y := t) (by rw [Real.dist_eq, sub_zero, ht]; linarith)
    simpa only [Real.norm_eq_abs, sub_zero, smul_eq_mul, ht] using this
  have n1 := abs_le.mp (near q (abs_of_pos q0))
  have n2 := abs_le.mp (near (-q) (by rw [abs_neg, abs_of_pos q0]))
  have c1 := curve_mid P p' p hq hq'
  have c2 := curve_mid P p' p hq' hq
  rw [add_neg_cancel, zero_div] at c1
  rw [neg_add_cancel, zero_div] at c2
  have c3 := hp ((p'+p)/2)
  have eq0 : e*q ≤ ε/8*q := by gcongr
  have eS : e*q ≤ ε := by
    have := mul_le_mul e1 (show q ≤ 1 by linarith) q0.le (by positivity)
    linarith
  have hD' : D z*q = curveAt θ F p' q J - curveAt θ F p' 0 J := by rw [hD]; field_simp
  constructor
  · have k1 : D z*q ≤ (lossAt θ F p + ε)*q := by
      rw [hD', add_mul]; linarith [n2.1]
    have k2 : (lossAt θ F p - ε)*q ≤ D z*q := by
      rw [hD', sub_mul]; linarith [n1.1]
    rw [abs_le]
    constructor <;> linarith [le_of_mul_le_mul_right k1 q0, le_of_mul_le_mul_right k2 q0]
  · rw [abs_le]; constructor <;> linarith

end OracleCount.CountCurve
