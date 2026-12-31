module

public import TautString.Concentrate
public import Information.Cells

/-! # The loss of the string converges in mean

`slope_l1`: E|n^{2/3} ∫(s - f)² - G ∫(f|f'|)^{2/3}| → 0 for the slope s of the string. The tube may be
chosen from the sample. The part of the loss above the cut-off of `Concentrate` is small in mean
by the fourth moments (`tail_small`), and the part below does not vary (`cutLoss_spread`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {lo hi : ℕ → ℝ} {S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} {x : ℝ}

/-- The mean of the part of the squared error at x above the cut-off. -/
def tailRisk (f : ℝ → ℝ) (S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (A : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ X, ((cube n * |S n X x - ext f x|)^2 - min (cube n * |S n X x - ext f x|) (cutAt f A x)^2)
    ∂sampleLaw f n

theorem above_min {y M : ℝ} (hy : 0 ≤ y) (hM : 0 < M) :
    0 ≤ y^2 - min y M^2 ∧ y^2 - min y M^2 ≤ y^2 ∧ y^2 - min y M^2 ≤ y^4/M^2 := by
  have h0 : 0 ≤ min y M := le_min hy hM.le
  have h1 := pow_le_pow_left₀ h0 (min_le_left y M) 2
  refine ⟨by linarith, by linarith [sq_nonneg (min y M)], ?_⟩
  rcases le_total y M with h | h
  · rw [min_eq_left h, sub_self]; positivity
  · rw [le_div_iff₀ (by positivity)]
    have : M^2 ≤ y^2 := pow_le_pow_left₀ hM.le h 2
    nlinarith [sq_nonneg (min y M), sq_nonneg y, mul_nonneg (sq_nonneg y) (sub_nonneg.2 this),
      mul_nonneg (sq_nonneg (min y M)) (sq_nonneg M)]

/-- **The part above the cut-off is small in mean.** -/
theorem tail_small (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo)
    (hr : Radius hi) (hS : SlopeOf f lo hi S) {δ : ℝ} (hδ : 0 < δ) : ∃ A : ℝ, 0 < A ∧
    ∀ᶠ n in atTop, Integrable (tailRisk f S A n) unitVol ∧ ∫ x, tailRisk f S A n x ∂unitVol ≤ δ := by
  have hprob := hf.prob
  obtain ⟨Z, hZ, herr⟩ := slope_errors hf hp hl hr
  obtain ⟨C₄, hC₄, h4⟩ := point_moment hf hl hr (k := 4) (by norm_num) hZ
  obtain ⟨C₁, hC₁, hdom⟩ := slope_dom hf hp hl hr
  obtain ⟨hSi, hSl⟩ := slope_risk hf hp hl hr hS
  have hne : ∀ᵐ x ∂unitVol, x ∉ Z := by
    unfold unitVol
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (Z.finite_toSet.measure_zero _))
  let C : ℝ := 324 + 81*C₄ + 1
  have hC : 0 < C := by positivity
  let I : ℝ := ∫ x, (1 + deriv f x^2) ∂unitVol
  have hbi : Integrable (fun x => 1 + deriv f x^2) unitVol := by
    refine (integrable_const 1).add (((deriv_sq_int hf).const_mul (1/2)).congr (ae_of_all _ fun x => ?_))
    change 1/2*(2*deriv f x^2) = deriv f x^2; ring
  have hI : 0 ≤ I := integral_nonneg fun x => by positivity
  let A : ℝ := √(2*C*(I+1)/δ)
  have hA : 0 < A := by positivity
  have hA2 : A^2 = 2*C*(I+1)/δ := Real.sq_sqrt (by positivity)
  let b (x : ℝ) : ℝ := C/A^2*(1 + deriv f x^2)
  have hb : ∫ x, b x ∂unitVol ≤ δ/2 := by
    simp only [b]
    rw [integral_const_mul, hA2]
    change C/(2*C*(I+1)/δ)*I ≤ δ/2
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hC hδ]
  have hbI : Integrable b unitVol := hbi.const_mul _
  -- measurability and the simple bounds
  have basic : ∀ᶠ n in atTop, Measurable (tailRisk f S A n) ∧
      ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ tailRisk f S A n x ∧ tailRisk f S A n x ≤ pointRisk f S n x := by
    filter_upwards [hS, hdom S hS 1 one_pos] with n hn ⟨z, _, _, _, z4⟩
    have m1 : Measurable fun p : (Fin n → ℝ) × ℝ => cube n * |S n p.1 p.2 - ext f p.2| :=
      (continuous_abs.measurable.comp
        (hn.1.sub (hf.dens.cont.measurable.comp measurable_snd))).const_mul _
    have m2 : Measurable fun p : (Fin n → ℝ) × ℝ => (cube n * |S n p.1 p.2 - ext f p.2|)^2 -
        min (cube n * |S n p.1 p.2 - ext f p.2|) (cutAt f A p.2)^2 :=
      (m1.pow_const 2).sub ((m1.min ((cutAt_meas A).comp measurable_snd)).pow_const 2)
    refine ⟨(StronglyMeasurable.integral_prod_left (μ := sampleLaw f n)
      (f := fun X x => (cube n * |S n X x - ext f x|)^2 -
        min (cube n * |S n X x - ext f x|) (cutAt f A x)^2) m2.stronglyMeasurable).measurable,
      fun x hx => ?_⟩
    have a (X : Fin n → ℝ) := above_min (y := cube n * |S n X x - ext f x|)
      (mul_nonneg (cube_nonneg n) (abs_nonneg _)) (cutAt_pos (f := f) (x := x) hA)
    refine ⟨integral_nonneg fun X => (a X).1, ?_⟩
    rw [pointRisk, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun X => (a X).1) ((z4 x hx).1.const_mul _)
      (ae_of_all _ fun X => ?_)
    beta_reduce
    rw [← mul_pow]; exact (a X).2.1
  -- the fourth moments
  have hpt : ∀ᵐ x ∂unitVol, ∀ᶠ n in atTop, tailRisk f S A n x ≤ b x := by
    filter_upwards [deriv_ae hf, hne] with x ⟨hx, _, hd2⟩ hxZ
    have h6 := h4 x (Ioo_subset_Icc_self hx) hxZ (deriv f x) hd2 1 one_pos
      (fun n X => |S n X x - ext f x|) (by
        filter_upwards [hS, herr S hS 1 one_pos] with n hn ⟨K, _, _, _, h⟩
        exact ⟨continuous_abs.measurable.comp ((slope_col hn.1 x).sub_const _),
          fun _ => abs_nonneg _, h.mono fun X hX => (hX x hx).2⟩) 1 one_pos
    filter_upwards [h6] with n ⟨i1, i2⟩
    have hc := cutAt_pos (f := f) (x := x) hA
    have a (X : Fin n → ℝ) := above_min (y := cube n * |S n X x - ext f x|)
      (mul_nonneg (cube_nonneg n) (abs_nonneg _)) hc
    have h7 : tailRisk f S A n x ≤ ∫ X, cube n^4/cutAt f A x^2 * |S n X x - ext f x|^4 ∂sampleLaw f n :=
      integral_mono_of_nonneg (ae_of_all _ fun X => (a X).1) (i1.const_mul _)
        (ae_of_all _ fun X => ((a X).2.2).trans_eq (by ring))
    rw [integral_const_mul] at h7
    refine h7.trans ?_
    have e4 : √(1^2*(2*deriv f x^2))^4 = 4*deriv f x^4 := by
      rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]; ring
    rw [e4, Real.sqrt_one] at i2
    rw [div_mul_eq_mul_div, cutAt_sq, div_le_iff₀ (by positivity)]
    refine i2.trans ?_
    have e5 : b x*(A^2*(1 + deriv f x^2)) = C*(1 + deriv f x^2)^2 := by
      simp only [b]; field_simp
    rw [e5]; simp only [C]
    nlinarith [sq_nonneg (deriv f x), sq_nonneg (deriv f x^2), mul_nonneg hC₄ (sq_nonneg (deriv f x)),
      mul_nonneg hC₄ (sq_nonneg (deriv f x^2))]
  have hI01 : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := (deriv_ae hf).mono fun x h => h.1
  -- Pratt's lemma for the excess over b
  let φ (n : ℕ) (x : ℝ) : ℝ := (Ioo (0:ℝ) 1).indicator (fun x => max (tailRisk f S A n x - b x) 0) x
  have hbx (x : ℝ) : 0 ≤ b x := by positivity
  have hφ : Tendsto (fun n => ∫ x, φ n x ∂unitVol) atTop (𝓝 0) := by
    have h := GridGeneral.pratt_eventually (φ := φ) (H := pointRisk f S) (φ' := fun _ => 0)
      (H' := fun x => tautG * (f x * |deriv f x|)^(2/3:ℝ))
      ((((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (Information.riskDensity_integrable hf)) : Integrable _ unitVol).const_mul _)
      (by
        filter_upwards [basic, hSi] with n ⟨m1, m2⟩ ⟨_, m3⟩
        refine ⟨(((m1.sub (((measurable_deriv f).pow_const 2).const_add 1 |>.const_mul _)).max
          measurable_const).indicator measurableSet_Ioo).aestronglyMeasurable, m3, fun x => ?_⟩
        by_cases hx : x ∈ Ioo (0:ℝ) 1
        · simp only [φ, indicator_of_mem hx]
          exact ⟨le_max_right _ _, max_le (by linarith [(m2 x hx).2, hbx x]) (pointRisk_nonneg n x)⟩
        · simp only [φ, indicator_of_notMem hx]
          exact ⟨le_rfl, pointRisk_nonneg n x⟩)
      (by
        filter_upwards [hpt] with x hx
        refine tendsto_const_nhds.congr' (hx.mono fun n h => ?_)
        by_cases hx : x ∈ Ioo (0:ℝ) 1
        · simp only [φ, indicator_of_mem hx]; exact (max_eq_right (by linarith)).symm
        · simp only [φ, indicator_of_notMem hx])
      (slope_point hf hp hl hr hS)
      (by
        have e : ∫ x, tautG * (f x * |deriv f x|)^(2/3:ℝ) ∂unitVol = tautG * roughness f := by
          rw [integral_const_mul, unitVol, ← intervalIntegral.integral_of_le zero_le_one]; rfl
        rw [e]; exact hSl)
    simpa using h
  refine ⟨A, hA, ?_⟩
  filter_upwards [basic, hSi, hφ.eventually_le_const (half_pos hδ)] with n ⟨m1, m2⟩ ⟨_, m3⟩ h1
  have i1 : Integrable (tailRisk f S A n) unitVol := m3.mono' m1.aestronglyMeasurable (by
    filter_upwards [hI01] with x hx
    rw [Real.norm_of_nonneg (m2 x hx).1]; exact (m2 x hx).2)
  have i2 : Integrable (φ n) unitVol := ((i1.sub hbI).sup (integrable_zero _ _ _)).indicator
    measurableSet_Ioo
  refine ⟨i1, ?_⟩
  have h2 := integral_mono_ae i1 (i2.add hbI) (hI01.mono fun x hx => by
    simp only [Pi.add_apply, φ, indicator_of_mem hx]
    linarith [le_max_left (tailRisk f S A n x - b x) 0])
  simp only [Pi.add_apply] at h2
  rw [integral_add i2 hbI] at h2
  linarith

/-- The scaled integrated squared error. -/
def scaledLoss (f : ℝ → ℝ) (n : ℕ) (T : ℝ → ℝ) : ℝ := cube n^2 * ∫ x, (T x - ext f x)^2 ∂unitVol

/-- **The loss of the slope converges in mean.** The radius is between lo n and hi n and may depend
on the sample. -/
theorem slope_l1 (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo)
    (hr : Radius hi) (hS : SlopeOf f lo hi S) :
    Tendsto (fun n => ∫ X, |scaledLoss f n (S n X) - tautG * roughness f| ∂sampleLaw f n) atTop
      (𝓝 0) := by
  have hprob := hf.prob
  obtain ⟨hSi, hSl⟩ := slope_risk hf hp hl hr hS
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA, hT⟩ := tail_small hf hp hl hr hS (show 0 < ε/5 by positivity)
  have h1 := (cutLoss_spread hf hp hl hr hS hA).eventually_lt_const (show 0 < ε/5 by positivity)
  have h2 := Metric.tendsto_nhds.1 hSl (ε/5) (by positivity)
  filter_upwards [hS, hSi, hT, h1, h2] with n hn ⟨i1, _⟩ ⟨_, t2⟩ h1 h2
  rw [Real.dist_eq] at h2 ⊢
  rw [sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  set P := sampleLaw f n
  let y (p : (Fin n → ℝ) × ℝ) : ℝ := cube n * |S n p.1 p.2 - ext f p.2|
  have m1 : Measurable y := (continuous_abs.measurable.comp
    (hn.1.sub (hf.dens.cont.measurable.comp measurable_snd))).const_mul _
  have hy (p) : 0 ≤ y p := mul_nonneg (cube_nonneg n) (abs_nonneg _)
  have ha (p : (Fin n → ℝ) × ℝ) := above_min (hy p) (cutAt_pos (f := f) (x := p.2) hA)
  have j1 : Integrable (fun p => y p^2) (P.prod unitVol) :=
    (i1.const_mul (cube n^2)).congr (ae_of_all _ fun p => (mul_pow _ _ _).symm)
  have j2 : Integrable (fun p => min (y p) (cutAt f A p.2)^2) (P.prod unitVol) :=
    j1.mono' ((m1.min ((cutAt_meas A).comp measurable_snd)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [(ha p).1])
  have j3 : Integrable (fun p => y p^2 - min (y p) (cutAt f A p.2)^2) (P.prod unitVol) := j1.sub j2
  let L (X : Fin n → ℝ) : ℝ := ∫ x, y (X, x)^2 ∂unitVol
  have eL (X : Fin n → ℝ) : scaledLoss f n (S n X) = L X := by
    simp only [scaledLoss, L]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [y]; rw [mul_pow, sq_abs])
  have iL : Integrable L P := j1.integral_prod_left
  have iQ : Integrable (cutLoss f S A n) P := j2.integral_prod_left
  let D (X : Fin n → ℝ) : ℝ := ∫ x, (y (X, x)^2 - min (y (X, x)) (cutAt f A x)^2) ∂unitVol
  have iD : Integrable D P := j3.integral_prod_left
  have eD : ∀ᵐ X ∂P, L X - cutLoss f S A n X = D X := by
    filter_upwards [j1.prod_right_ae, j2.prod_right_ae] with X h3 h4
    exact (integral_sub h3 h4).symm
  have hD (X) : 0 ≤ D X := integral_nonneg fun x => (ha (X, x)).1
  have sD : ∫ X, D X ∂P ≤ ε/5 := by
    simp only [D]; rw [integral_integral_swap j3]; exact t2
  have sL : ∫ X, L X ∂P = ∫ x, pointRisk f S n x ∂unitVol := by
    simp only [L]; rw [integral_integral_swap j1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [pointRisk]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => mul_pow _ _ _)
  set q := ∫ X, cutLoss f S A n X ∂P
  have sq : ∫ X, L X ∂P - q = ∫ X, D X ∂P := by
    rw [← integral_sub iL iQ]; exact integral_congr_ae eD
  rw [← sL] at h2
  simp only [eL]
  have h3 : ∫ X, |L X - tautG * roughness f| ∂P ≤
      ∫ X, (D X + |cutLoss f S A n X - q| + |q - tautG * roughness f|) ∂P := by
    refine integral_mono_ae (iL.sub (integrable_const _)).abs ((iD.add
      (iQ.sub (integrable_const _)).abs).add (integrable_const _)) (eD.mono fun X hX => ?_)
    beta_reduce
    have e : L X - tautG * roughness f = D X + (cutLoss f S A n X - q) + (q - tautG * roughness f) := by
      rw [← hX]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
    rw [abs_of_nonneg (hD X)]
  have k1 : Integrable (fun X => |cutLoss f S A n X - q|) P := (iQ.sub (integrable_const _)).abs
  have k2 : Integrable (fun X => D X + |cutLoss f S A n X - q|) P := iD.add k1
  rw [integral_add k2 (integrable_const _), integral_add iD k1] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  have h4 : |q - tautG * roughness f| ≤ 2*(ε/5) := by
    have h5 : 0 ≤ ∫ X, D X ∂P := integral_nonneg hD
    rw [abs_lt] at h2
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  linarith

/-- **The loss of the slope and of the histogram converges in mean.** -/
theorem rule_l1 (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo)
    (hr : Radius hi) {H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hS : HistOf f lo hi S H)
    (T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (hT : T = S ∨ T = H) :
    Tendsto (fun n => ∫ X, |scaledLoss f n (T n X) - tautG * roughness f| ∂sampleLaw f n) atTop
      (𝓝 0) := by
  have hprob := hf.prob
  have hSl := slope_l1 hf hp hl hr hS.slope
  rcases hT with rfl | rfl
  · exact hSl
  obtain ⟨i1, l1⟩ := rule_risk hf hp hl hr hS S (.inl rfl)
  obtain ⟨i2, _⟩ := rule_risk hf hp hl hr hS T (.inr rfl)
  obtain ⟨i3, l3⟩ := hist_near hf hp hl hr hS
  -- the losses of the slope and of the histogram are close in mean
  let c (n : ℕ) : ℝ := cube n^2 * ∫ p, |(T n p.1 p.2 - ext f p.2)^2 - (S n p.1 p.2 - ext f p.2)^2|
    ∂(sampleLaw f n).prod unitVol
  have hc : Tendsto c atTop (𝓝 0) := by
    have key := tendsto_of_close (c := fun n => cube n^2 * ∫ p, (S n p.1 p.2 - ext f p.2)^2
      ∂(sampleLaw f n).prod unitVol + c n) l3 l1 (mul_nonneg tautG_pos.le (roughness_nonneg hf))
      fun η hη => by
        filter_upwards [i1, i2, i3] with n j1 j2 j3
        have e (a b : ℝ) : (1+1/η)*(cube n^2*a) + η*(cube n^2*b) = cube n^2*((1+1/η)*a + η*b) := by
          ring
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (integral_nonneg fun _ => abs_nonneg _)), e]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (j3.const_mul _) (j1.const_mul _)]
        exact integral_mono (j2.sub j1).abs ((j3.const_mul _).add (j1.const_mul _))
          fun p => sq_close hη _ _ _
    simpa using key.sub l1
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
    (by simpa using hSl.add hc)
  filter_upwards [i1, i2] with n j1 j2
  have g (R : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (j : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      (R n p.1 p.2 - ext f p.2)^2) ((sampleLaw f n).prod unitVol)) :
      Integrable (fun X => scaledLoss f n (R n X)) (sampleLaw f n) :=
    j.integral_prod_left.const_mul _
  have j4 : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      |(T n p.1 p.2 - ext f p.2)^2 - (S n p.1 p.2 - ext f p.2)^2|) ((sampleLaw f n).prod unitVol) :=
    (j2.sub j1).abs
  have j5 : Integrable (fun X => cube n^2 * ∫ x, |(T n X x - ext f x)^2 - (S n X x - ext f x)^2| ∂unitVol)
      (sampleLaw f n) := j4.integral_prod_left.const_mul _
  have e : c n = ∫ X, cube n^2 * ∫ x, |(T n X x - ext f x)^2 - (S n X x - ext f x)^2| ∂unitVol
      ∂sampleLaw f n := by
    rw [integral_const_mul]; simp only [c]; rw [integral_prod _ j4]
  have j6 : Integrable (fun X => |scaledLoss f n (S n X) - tautG * roughness f|) (sampleLaw f n) :=
    ((g S j1).sub (integrable_const _)).abs
  rw [e, ← integral_add j6 j5]
  refine integral_mono_ae ((g T j2).sub (integrable_const _)).abs (j6.add j5) ?_
  filter_upwards [j1.prod_right_ae, j2.prod_right_ae] with X k1 k2
  have h1 : |scaledLoss f n (T n X) - scaledLoss f n (S n X)| ≤
      cube n^2 * ∫ x, |(T n X x - ext f x)^2 - (S n X x - ext f x)^2| ∂unitVol := by
    simp only [scaledLoss]
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (cube n)), ← integral_sub k2 k1]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)
  have h2 := abs_add_le (scaledLoss f n (T n X) - scaledLoss f n (S n X))
    (scaledLoss f n (S n X) - tautG * roughness f)
  rw [sub_add_sub_cancel] at h2
  linarith

end OracleCount.TautString
