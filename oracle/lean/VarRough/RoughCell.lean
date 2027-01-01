module

public import VarRough.RoughLaw
public import CountClt.LimitVar
import Mathlib.Tactic

/-! # The count on one cell of a rough density

`rough_cell`: let f be in H¹[0,1] and continuous, with f(x) > 0 and the derivative a ≠ 0 at x, and
let x be a Lebesgue point of the derivative. Take windows of length λ/n^(1/3) near x. Then the
scaled count of the window and its number of observations have jointly the same limit law as for a
density of the class `Smooth`, in the Poisson model. The two laws are compared with test functions
Ψ(y,z) that are bounded by one, Lipschitz in y, and only measurable in z. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open OracleCount.CLT GeneralPilot OracleCount.AlmostSure

variable {f φ γ F G : ℝ → ℝ} {a x c d s t lam L y : ℝ} {u v : ℕ → ℝ} {n : ℕ}
variable {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The tangent of f at x, if f has the derivative a there. -/
def tangentAt (f : ℝ → ℝ) (a x y : ℝ) : ℝ := f x + a*(y-x)

theorem unitLen_const (f : ℝ → ℝ) (a : ℝ) (n : ℕ) (hy : 0 ≤ f y) :
    unitLen f (fun _ => a) n y = (f y/a^2)^(1/3:ℝ)/(n:ℝ)^(1/3:ℝ) := by
  rw [unitLen, mul_comm, ← div_div, Real.div_rpow (by positivity) (by positivity)]

/-! ### The units -/

theorem Model.tangent_pos (hM : Model f a x c d s t φ γ F G) (hy : y ∈ Icc c d) :
    0 < tangentAt f a x y := by
  have h1 : s*c ≤ s*y := mul_le_mul_of_nonneg_left hy.1 hM.pos.le
  have h2 : s*y ≤ s*d := mul_le_mul_of_nonneg_left hy.2 hM.pos.le
  rw [tangentAt, hM.tangent y hy]
  exact mul_pos hM.pos (hM.smooth.pos ⟨by linarith [hM.low'], by linarith [hM.high']⟩)

theorem Model.unitLen (hM : Model f a x c d s t φ γ F G) (n : ℕ) (hy : y ∈ Ioo c d) :
    unitLen φ γ n (t+s*y) = s*unitLen (tangentAt f a x) (fun _ => a) n y := by
  have hs := hM.pos
  have h1 := hM.tangent y (Ioo_subset_Icc_self hy)
  have h2 := hM.tangent_pos (Ioo_subset_Icc_self hy)
  have e : φ (t+s*y)/(n*γ (t+s*y)^2) = s^3*(tangentAt f a x y/(n*a^2)) := by
    rw [hM.slope y hy, tangentAt, h1]; field_simp
  have e3 : (s^3)^(1/3:ℝ) = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  rw [CLT.unitLen, e, Real.mul_rpow (by positivity) (by positivity), e3, CLT.unitLen]

theorem Model.unitMass (hM : Model f a x c d s t φ γ F G) (n : ℕ) (hy : y ∈ Ioo c d) :
    unitMass φ γ n (t+s*y) = unitMass (tangentAt f a x) (fun _ => a) n y := by
  have h1 := hM.tangent y (Ioo_subset_Icc_self hy)
  rw [CLT.unitMass, CLT.unitMass, hM.unitLen n hy]
  change _ = n*(f x + a*(y-x))*_
  rw [h1]; ring

theorem Model.winSize (hM : Model f a x c d s t φ γ F G) (n : ℕ) {p q : ℝ} (hp : p ∈ Ioo c d)
    (hpq : p ≤ q) (hq : q ≤ d) (w : Batch) : winSize φ γ n (t+s*p) (t+s*q) (zoom t s w) =
      winSize (tangentAt f a x) (fun _ => a) n p q w := by
  have hs := hM.pos
  have e1 : winMass φ n (t+s*p) (t+s*q) = winMass (tangentAt f a x) n p q := by
    have h1 := intervalIntegral.smul_integral_comp_add_mul φ s t (a := p) (b := q)
    rw [winMass, winMass, ← h1, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hpq] at hz
    exact (hM.tangent z ⟨hp.1.le.trans hz.1, hz.2.trans hq⟩).symm
  have e2 : SignType.sign (a/s^2) = SignType.sign a := by
    rw [div_eq_mul_inv, sign_mul, sign_pos (show 0 < (s^2)⁻¹ by positivity), mul_one]
  rw [CLT.winSize, CLT.winSize, hM.slope p hp, e1, e2, cnt_zoom hs]

theorem NearSeq.inside (hs : NearSeq x lam u v) (hl : 0 < lam) (hc : c < x) (hd : x < d) :
    ∀ᶠ n in atTop, c < u n ∧ u n < v n ∧ v n < d := by
  obtain ⟨K, hK, hr⟩ := hs.ratio hl
  have hm : 0 < min (x-c) (d-x) := lt_min (sub_pos.mpr hc) (sub_pos.mpr hd)
  filter_upwards [hr, hs.width.eventually_lt_const (show 0 < min (x-c) (d-x)/K by positivity)]
    with n ⟨h1, h2⟩ h3
  rw [lt_div_iff₀' hK] at h3
  have h4 := h3.trans_le (min_le_left _ _)
  have h5 := h3.trans_le (min_le_right _ _)
  have b1 := (abs_le.mp (h2 _ ⟨le_rfl, h1.le⟩)).1
  have b2 := (abs_le.mp (h2 _ ⟨h1.le, le_rfl⟩)).2
  exact ⟨by linarith, h1, by linarith⟩

theorem NearSeq.left (hs : NearSeq x lam u v) (hl : 0 < lam) : Tendsto u atTop (𝓝 x) := by
  obtain ⟨K, hK, hr⟩ := hs.ratio hl
  have h1 := hs.width.const_mul K
  rw [mul_zero] at h1
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ h1
  filter_upwards [hr] with n ⟨h2, h3⟩
  exact h3 _ ⟨le_rfl, h2.le⟩

/-- The number of units in a window of length λ/n^(1/3) near x. -/
def cellUnits (f : ℝ → ℝ) (a x lam : ℝ) : ℝ := lam/(f x/a^2)^(1/3:ℝ)

/-- The windows in the units of φ. -/
theorem Model.seq (hM : Model f a x c d s t φ γ F G) (hfx : 0 < f x) (ha : a ≠ 0)
    (hs : NearSeq x lam u v) (hl : 0 < lam) (h0 : ∀ n, c ≤ u n ∧ u n < v n ∧ v n ≤ d) :
    WinSeq φ γ (cellUnits f a x lam) (fun n => t+s*u n) fun n => t+s*v n := by
  have hs0 := hM.pos
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (h0 n).1 hs0.le
    linarith [hM.low']
  · have := mul_lt_mul_of_pos_left (h0 n).2.1 hs0
    linarith
  · have := mul_le_mul_of_nonneg_left (h0 n).2.2 hs0.le
    linarith [hM.high']
  · have h1 : Tendsto (fun n => (tangentAt f a x (u n)/a^2)^(1/3:ℝ)) atTop
        (𝓝 ((f x/a^2)^(1/3:ℝ))) := by
      have hc : Continuous fun y => tangentAt f a x y/a^2 := by unfold tangentAt; fun_prop
      have h2 := (hc.tendsto x).comp (hs.left hl)
      have e : tangentAt f a x x = f x := by simp [tangentAt]
      rw [e] at h2
      exact h2.rpow_const (Or.inr (by norm_num))
    refine (hs.len.div h1 (by positivity)).congr' ?_
    filter_upwards [hs.inside hl hM.left hM.right, eventually_gt_atTop 0] with n ⟨h2, h3, h4⟩ hn
    have hp := hM.tangent_pos (y := u n) ⟨h2.le, (h3.trans h4).le⟩
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    change _ = ((t+s*v n) - (t+s*u n))/CLT.unitLen φ γ n (t+s*u n)
    rw [hM.unitLen n ⟨h2, h3.trans h4⟩, unitLen_const _ _ _ hp.le]
    have : 0 < (tangentAt f a x (u n)/a^2)^(1/3:ℝ) := by positivity
    rw [Pi.div_apply]
    field_simp; ring

/-! ### The comparison -/

/-- **One cell.** The case of windows inside of the piece. -/
theorem Model.cell (hM : Model f a x c d s t φ γ F G) (hf : H1Density f) (hfc : Continuous f)
    (hd : HasDerivAt f a x) (ha : a ≠ 0) (hfx : 0 < f x) (hL : LebesguePt f a x)
    (hs : NearSeq x lam u v) (hl : 0 < lam) (h0 : ∀ n, c ≤ u n ∧ u n < v n ∧ v n ≤ d)
    (hw : IsWin win) : ∃ D : WinCase (cellUnits f a x lam), ∀ ϑ : ℝ, 0 < ϑ → ∀ᶠ n : ℕ in atTop,
      ∀ Ψ : ℝ → ℝ → ℝ, Measurable (Function.uncurry Ψ) → (∀ y z, |Ψ y z| ≤ 1) →
      (∀ y y' z, |Ψ y z - Ψ y' z| ≤ |y-y'|) →
      |(∫ w, Ψ (win f n (u n) (v n) w/√(CLT.unitMass (tangentAt f a x) (fun _ => a) n (u n)))
          (CLT.winSize (tangentAt f a x) (fun _ => a) n (u n) (v n) w) ∂poissonSample (densLaw f) n) -
        ∫ w, Ψ (D.count n w) (D.size n w) ∂poissonSample (densLaw D.f) n| ≤ ϑ := by
  have hseq := hM.seq hfx ha hs hl h0
  let D : WinCase (cellUnits f a x lam) := ⟨φ, γ, _, _, win, hM.smooth, hseq, hw⟩
  refine ⟨D, fun ϑ hϑ => ?_⟩
  have hφ := hM.smooth
  have := hφ.prob
  have := hf.prob
  have hU : 0 < cellUnits f a x lam := by unfold cellUnits; positivity
  have hin := hs.inside hl hM.left hM.right
  have hc : ∀ᶠ n in atTop, c < u n ∧ v n < d := hin.mono fun n h => ⟨h.1, h.2.2⟩
  have hR := hM.rough hd hf.ac.intervalIntegrable_deriv hL hs hl hc
  let e := ϑ/8
  have he : 0 < e := by positivity
  have hrt : Tendsto (fun n : ℕ => √(2*((densLaw D.f).real (Ico (D.u n) (D.v n)) + 1/n)*1)) atTop
      (𝓝 0) := by
    simpa using (((D.prob_tendsto.add tendsto_one_div_atTop_nhds_zero_nat).const_mul 2).mul_const
      1).sqrt
  filter_upwards [hM.law_close hf hfc hR hs hl hc he, rough_stable hR hφ hseq hU he hw hw, hin,
    hrt.eventually_le_const he, D.prob_tendsto.eventually_le_const one_half_pos,
    eventually_ge_atTop 4] with n h1 h2 ⟨h3, h4, h5⟩ h6 h7 hn4 Ψ hΨ hΨ1 hΨ2
  have hn : 0 < n := by omega
  have hmem : u n ∈ Ioo c d := ⟨h3, h4.trans h5⟩
  set P := poissonSample (densLaw φ) n
  set W := Ico (t+s*u n) (t+s*v n)
  have huv : t+s*u n < t+s*v n := hseq.lt n
  set N := CLT.unitMass φ γ n (t+s*u n)
  have hN : 0 < N := hφ.unitMass_pos hn (hseq.mem_left n)
  have hrN : 0 < √N := Real.sqrt_pos.mpr hN
  -- the statistic for the target F
  let Φ (w : Batch) : ℝ := Ψ (win F n (t+s*u n) (t+s*v n) w/√N) (D.size n w)
  have fF := hw.measurable hM.cont hn huv
  have fφ := hw.measurable hφ.cont hn huv
  have fs : Measurable[countField W] (D.size n) := D.size_field n
  have hΦ : Measurable[countField W] Φ := by
    let _ : MeasurableSpace Batch := countField W
    exact hΨ.comp ((fF.div_const _).prodMk fs)
  have mΦ : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  have hz : Zoomed f F n n t s c d := ⟨hn, hn, hM.pos, hM.low, hM.high, hM.low', hM.high',
    fun y hy => by rw [hM.target y hy]; ring⟩
  have e1 (w : Batch) : Ψ (win f n (u n) (v n) w/√(CLT.unitMass (tangentAt f a x) (fun _ => a) n
      (u n))) (CLT.winSize (tangentAt f a x) (fun _ => a) n (u n) (v n) w) = Φ (zoom t s w) := by
    have a1 := congrFun (hz.win_eq hw h3.le h4 h5.le) w
    rw [a1, ← hM.unitMass n hmem, ← hM.winSize n hmem h4.le h5.le]; rfl
  simp only [e1]
  have b1 : |(∫ w, Φ (zoom t s w) ∂poissonSample (densLaw f) n) - ∫ w, Φ w ∂P| ≤ 2*e :=
    integral_close (mΦ.comp (zoom_meas t s)) mΦ (fun _ => hΨ1 _ _) (fun _ => hΨ1 _ _) fun r =>
      h1 {w | r ≤ Φ w} (by
        let _ : MeasurableSpace Batch := countField W
        exact measurableSet_le measurable_const hΦ)
  -- the two targets
  let B : Set Batch := {w | e*√N < |win F n (t+s*u n) (t+s*v n) w - win φ n (t+s*u n) (t+s*v n) w|}
  have fB : MeasurableSet[countField W] B := by
    let _ : MeasurableSpace Batch := countField W
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (fF.sub fφ))
  have mB : MeasurableSet B := countField_le _ _ fB
  have b2 : P.real B ≤ 2*e := by
    have a1 := window_tv (densLaw φ) measurableSet_Ico h7 hn4 (Φ := B.indicator 1)
      (by
        let _ : MeasurableSpace Batch := countField W
        exact measurable_one.indicator fB)
      ((memLp_const (1:ℝ)).indicator mB.nullMeasurableSet)
    have a2 : ∫ w, (B.indicator (1 : Batch → ℝ) w)^2 ∂P ≤ 1 := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) (integrable_const 1)
        (ae_of_all _ fun w => ?_)).trans (by simp)
      by_cases h : w ∈ B <;> simp [h]
    have a3 : ∫ w, B.indicator (1 : Batch → ℝ) w ∂P = P.real B := integral_indicator_one mB
    have a4 : ∫ X, B.indicator (1 : Batch → ℝ) (draw n X) ∂iidLaw (densLaw φ) n =
        (iidLaw (densLaw φ) n).real {X | draw n X ∈ B} :=
      integral_indicator_one (measurable_draw n mB)
    rw [a3, a4] at a1
    have a5 : (iidLaw (densLaw φ) n).real {X | draw n X ∈ B} ≤ e := h2
    have a6 := (abs_le.mp (a1.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left a2
      (by positivity))).trans h6))).1
    linarith
  have mc : Measurable fun w => Ψ (D.count n w) (D.size n w) :=
    hΨ.comp (((fφ.mono (countField_le _) le_rfl).div_const _).prodMk
      (fs.mono (countField_le _) le_rfl))
  have i1 : Integrable Φ P := Integrable.of_bound mΦ.aestronglyMeasurable 1
    (ae_of_all _ fun _ => hΨ1 _ _)
  have i2 : Integrable (fun w => Ψ (D.count n w) (D.size n w)) P :=
    Integrable.of_bound mc.aestronglyMeasurable 1 (ae_of_all _ fun _ => hΨ1 _ _)
  have b3 : |(∫ w, Φ w ∂P) - ∫ w, Ψ (D.count n w) (D.size n w) ∂P| ≤ e + 2*(2*e) := by
    rw [← integral_sub i1 i2]
    have i3 : Integrable (fun w => e + 2*B.indicator (1 : Batch → ℝ) w) P :=
      (integrable_const _).add (((integrable_const (1:ℝ)).indicator mB).const_mul 2)
    have a1 := norm_integral_le_of_norm_le i3 (f := fun w => Φ w - Ψ (D.count n w) (D.size n w))
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]
        by_cases h : w ∈ B
        · rw [indicator_of_mem h, Pi.one_apply]
          have := abs_sub (Φ w) (Ψ (D.count n w) (D.size n w))
          linarith [hΨ1 (win F n (t+s*u n) (t+s*v n) w/√N) (D.size n w),
            hΨ1 (D.count n w) (D.size n w)]
        · rw [indicator_of_notMem h, mul_zero, add_zero]
          refine (hΨ2 _ _ _).trans ?_
          change |win F n _ _ w/√N - win φ n _ _ w/√N| ≤ e
          rw [← sub_div, abs_div, abs_of_pos hrN, div_le_iff₀ hrN]
          exact not_lt.mp h)
    have i4 : Integrable (B.indicator (1 : Batch → ℝ)) P := (integrable_const (1:ℝ)).indicator mB
    have a2 : ∫ w, (e + 2*B.indicator (1 : Batch → ℝ) w) ∂P = e + 2*P.real B := by
      rw [integral_add (integrable_const _) (i4.const_mul 2), integral_const_mul,
        integral_indicator_one mB]
      simp
    rw [Real.norm_eq_abs, a2] at a1
    linarith
  have h8 := abs_add_le ((∫ w, Φ (zoom t s w) ∂poissonSample (densLaw f) n) - ∫ w, Φ w ∂P)
    ((∫ w, Φ w ∂P) - ∫ w, Ψ (D.count n w) (D.size n w) ∂P)
  rw [sub_add_sub_cancel] at h8
  have : 8*e = ϑ := by simp only [e]; ring
  exact h8.trans (by linarith)

/-- **The limit law of one cell.** -/
theorem rough_cell (hf : H1Density f) (hfc : Continuous f) (hx : x ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt f a x) (ha : a ≠ 0) (hfx : 0 < f x) (hL : LebesguePt f a x)
    (hs : NearSeq x lam u v) (hl : 0 < lam) (hw : IsWin win) :
    ∃ D : WinCase (cellUnits f a x lam), ∀ ϑ : ℝ, 0 < ϑ → ∀ᶠ n : ℕ in atTop,
      ∀ Ψ : ℝ → ℝ → ℝ, Measurable (Function.uncurry Ψ) → (∀ y z, |Ψ y z| ≤ 1) →
      (∀ y y' z, |Ψ y z - Ψ y' z| ≤ |y-y'|) →
      |(∫ w, Ψ (win f n (u n) (v n) w/√(CLT.unitMass (tangentAt f a x) (fun _ => a) n (u n)))
          (CLT.winSize (tangentAt f a x) (fun _ => a) n (u n) (v n) w) ∂poissonSample (densLaw f) n) -
        ∫ w, Ψ (D.count n w) (D.size n w) ∂poissonSample (densLaw D.f) n| ≤ ϑ := by
  classical
  obtain ⟨c, d, s, t, φ, γ, F, G, hM⟩ := exists_model hf ha hfx hx
  have hin := hs.inside hl hM.left hM.right
  let A (n : ℕ) : Prop := c < u n ∧ u n < v n ∧ v n < d
  let u' (n : ℕ) : ℝ := if A n then u n else c
  let v' (n : ℕ) : ℝ := if A n then v n else d
  have hu (n) (h : A n) : u' n = u n ∧ v' n = v n := by simp [u', v', h]
  have hs' : NearSeq x lam u' v' := by
    refine ⟨hs.len.congr' ?_, hs.near.imp fun R hR => ?_⟩
    · filter_upwards [hin] with n h; rw [(hu n h).1, (hu n h).2]
    · filter_upwards [hin, hR] with n h h1; rw [(hu n h).1]; exact h1
  obtain ⟨D, hD⟩ := hM.cell hf hfc hd ha hfx hL hs' hl (fun n => by
    by_cases h : A n
    · rw [(hu n h).1, (hu n h).2]; exact ⟨h.1.le, h.2.1, h.2.2.le⟩
    · simp only [u', v', h, ite_false]; exact ⟨le_rfl, hM.left.trans hM.right, le_rfl⟩) hw
  refine ⟨D, fun ϑ hϑ => ?_⟩
  filter_upwards [hD ϑ hϑ, hin] with n h1 h
  rwa [(hu n h).1, (hu n h).2] at h1

end OracleCount.VarRough
