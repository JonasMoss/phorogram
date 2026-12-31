module

public import StringLine.TailInt
public import StringLine.CrudeMean

/-! # The density in a tail

f is nonincreasing on [c,∞), and the integral of f'² over (c,∞) is at most κ = ν³. For ε = s³ the end
zone begins at a point d with f(d) = 4νs. There is a point t > d with mass ε/2 beyond it. If the
largest observation is beyond t, the conditions of `ZoneAt` hold (`exists_zone`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {f : ℝ → ℝ} {a b c d h s u x y κ ν : ℝ}

/-- f is a density on the line, and in H¹ on [a,∞). To the left of a it may be any density. -/
structure RightH1 (f : ℝ → ℝ) (a : ℝ) : Prop where
  density : SquareDensity f
  meas : Measurable f
  cont : ContinuousOn f (Ici a)
  int : ∀ x y, a ≤ x → x ≤ y → IntervalIntegrable (deriv f) volume x y
  ftc : ∀ x y, a ≤ x → x ≤ y → f y - f x = ∫ t in x..y, deriv f t
  deriv_sq : IntegrableOn (fun x => deriv f x ^ 2) (Ioi a)

theorem RightH1.mono (h : RightH1 f a) (hab : a ≤ b) : RightH1 f b :=
  ⟨h.density, h.meas, h.cont.mono (Ici_subset_Ici.mpr hab), fun x y hx => h.int x y (hab.trans hx),
    fun x y hx => h.ftc x y (hab.trans hx), h.deriv_sq.mono_set (Ioi_subset_Ioi hab)⟩

theorem RightH1.sq_int (h : RightH1 f a) (hx : a ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => deriv f t ^ 2) volume x y :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
    (h.deriv_sq.mono_set fun _ ht => hx.trans_lt ht.1)

theorem _root_.OracleCount.LineH1.right (h : LineH1 f) (a : ℝ) : RightH1 f a :=
  ⟨h.density, (LineRisk.lineH1_cont h).measurable, (LineRisk.lineH1_cont h).continuousOn,
    fun x y _ _ => LineRisk.lineH1_int h x y, fun x y _ _ => LineRisk.lineH1_ftc h x y,
    h.deriv_sq.integrableOn⟩

/-- f is nonincreasing to the right of c, with energy at most κ there. -/
structure TailOf (f : ℝ → ℝ) (c κ : ℝ) : Prop where
  h1 : RightH1 f c
  anti : AntitoneOn f (Ici c)
  energy : ∫ x in Ioi c, deriv f x ^ 2 ≤ κ

theorem lineCDF_top (hf : SquareDensity f) : Tendsto (lineCDF f) atTop (𝓝 1) := by
  rw [← hf.total]
  exact (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated hf.integrable

namespace TailOf
variable (hT : TailOf f c κ)
include hT

theorem falls : Falls f (lineCDF f) c := by
  have hf := hT.h1.density
  refine ⟨hf.nonneg, hT.anti, fun y z hy hyz => ?_, fun y z hy hyz => ?_⟩
  · rw [lineCDF_sub hf]
    have := intervalIntegral.integral_mono_on (μ := volume) hyz (intervalIntegrable_const (c := f z))
      hf.integrable.intervalIntegrable fun t ht => hT.anti (show c ≤ t from hy.trans ht.1)
        (show c ≤ z from hy.trans hyz) ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [lineCDF_sub hf]
    have := intervalIntegral.integral_mono_on (μ := volume) hyz hf.integrable.intervalIntegrable
      (intervalIntegrable_const (c := f y)) fun t ht => hT.anti (show c ≤ y from hy)
        (show c ≤ t from hy.trans ht.1) ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- The square of an increment. -/
theorem step_sq (hx : c ≤ x) (hxy : x ≤ y) : (f x - f y)^2 ≤ (y-x) * ∫ t in x..y, deriv f t^2 := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have h1 := SharpRisk.int_sq_split hxy (hT.h1.int x y hx hxy.le)
    (hT.h1.sq_int hx hxy.le)
  have h2 : 0 ≤ ∫ t in x..y, (deriv f t - (∫ t in x..y, deriv f t)/(y-x))^2 :=
    intervalIntegral.integral_nonneg hxy.le fun _ _ => sq_nonneg _
  have hd : 0 < y-x := sub_pos.mpr hxy
  rw [← hT.h1.ftc x y hx hxy.le] at h1 h2
  have h3 : (f y - f x)^2/(y-x) ≤ ∫ t in x..y, deriv f t^2 := by linarith
  rw [div_le_iff₀ hd] at h3
  linarith

theorem energy_le (hx : c ≤ x) (hxy : x ≤ y) : ∫ t in x..y, deriv f t^2 ≤ κ := by
  rw [intervalIntegral.integral_of_le hxy]
  exact (setIntegral_mono_set hT.h1.deriv_sq (ae_of_all _ fun t => sq_nonneg _)
    (ae_of_all _ fun t (ht : t ∈ Ioc x y) => (hx.trans_lt ht.1 : t ∈ Ioi c))).trans hT.energy

theorem step (hx : c ≤ x) (hxy : x ≤ y) : (f x - f y)^2 ≤ (y-x)*κ :=
  (hT.step_sq hx hxy).trans (mul_le_mul_of_nonneg_left (hT.energy_le hx hxy) (by linarith))

/-- The bias. -/
theorem bias (hh : 0 < h) (hb : c+h ≤ b) :
    ∫⁻ x in Ici b, ENNReal.ofReal ((f (x-h) - f (x+h))^2) ≤ ENNReal.ofReal (4*h^2*κ) := by
  let φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (deriv f t^2)
  have hφ : Measurable φ := ((measurable_deriv f).pow_const 2).ennreal_ofReal
  have hκ : 0 ≤ κ := (integral_nonneg fun _ => sq_nonneg _).trans hT.energy
  have h1 (x : ℝ) (hx : x ∈ Ici b) : ENNReal.ofReal ((f (x-h) - f (x+h))^2) ≤
      ENNReal.ofReal (2*h) * ∫⁻ t in Ioc (x-h) (x+h), φ t := by
    have hx' : b ≤ x := hx
    have g1 := hT.step_sq (x := x-h) (y := x+h) (by linarith) (by linarith)
    rw [show x+h-(x-h) = 2*h by ring, intervalIntegral.integral_of_le (by linarith)] at g1
    refine (ENNReal.ofReal_le_ofReal g1).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
      (hT.h1.deriv_sq.mono_set fun t ht => (by linarith [ht.1] : c < t)) (ae_of_all _ fun _ => sq_nonneg _)]
  have hm : MeasurableSet {P : ℝ × ℝ | P.1-h < P.2 ∧ P.2 ≤ P.1+h} :=
    (measurableSet_lt (measurable_fst.sub_const h) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const h))
  have h2 : ∫⁻ x in Ici b, ∫⁻ t in Ioc (x-h) (x+h), φ t ≤ ENNReal.ofReal (2*h) * ENNReal.ofReal κ := by
    calc _ = ∫⁻ x in Ici b, ∫⁻ t, {P : ℝ × ℝ | P.1-h < P.2 ∧ P.2 ≤ P.1+h}.indicator
          (fun P => φ P.2) (x,t) := by
          refine lintegral_congr fun x => ?_
          rw [← lintegral_indicator measurableSet_Ioc]; rfl
      _ = ∫⁻ t, ∫⁻ x in Ici b, {P : ℝ × ℝ | P.1-h < P.2 ∧ P.2 ≤ P.1+h}.indicator
          (fun P => φ P.2) (x,t) := lintegral_lintegral_swap
            ((hφ.comp measurable_snd).indicator hm).aemeasurable
      _ ≤ ∫⁻ t, (Ioi c).indicator (fun t => ENNReal.ofReal (2*h) * φ t) t := by
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ Ioi c
          · rw [indicator_of_mem ht]
            calc _ ≤ ∫⁻ x, (Icc (t-h) (t+h)).indicator (fun _ => φ t) x := by
                  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x => ?_)
                  by_cases hx : (x,t) ∈ {P : ℝ × ℝ | P.1-h < P.2 ∧ P.2 ≤ P.1+h}
                  · rw [indicator_of_mem hx, indicator_of_mem
                      (show x ∈ Icc (t-h) (t+h) from ⟨by linarith [hx.2], by linarith [hx.1]⟩)]
                  · rw [indicator_of_notMem hx]; exact zero_le
              _ = _ := by
                  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]
                  congr 2; ring
          · rw [indicator_of_notMem ht, nonpos_iff_eq_zero]
            rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ici fun x hx => ?_]
            · simp
            · refine indicator_of_notMem (fun h3 => ht ?_) _
              have hx : b ≤ x := hx
              exact (by linarith [h3.1] : c < t)
      _ = ENNReal.ofReal (2*h) * ∫⁻ t in Ioi c, φ t := by
          rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hφ]
      _ ≤ _ := by
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal hT.h1.deriv_sq
            (ae_of_all _ fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hT.energy
  calc _ ≤ ∫⁻ x in Ici b, ENNReal.ofReal (2*h) * ∫⁻ t in Ioc (x-h) (x+h), φ t :=
        setLIntegral_mono' measurableSet_Ici h1
    _ ≤ ENNReal.ofReal (2*h) * (ENNReal.ofReal (2*h) * ENNReal.ofReal κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- f takes each value between 0 and f(b) beyond b. -/
theorem exists_level (hb : c ≤ b) (ha : 0 < a) (hab : a ≤ f b) : ∃ d, b ≤ d ∧ f d = a := by
  have hf := hT.h1.density
  obtain ⟨y, hy, h1⟩ : ∃ y, b ≤ y ∧ f y ≤ a := by
    refine ⟨b+1/a, by linarith [show 0 < 1/a by positivity], ?_⟩
    have h2 := hT.falls.lo b (b+1/a) hb (by linarith [show 0 < 1/a by positivity])
    have h3 := (lineCDF_mem hf (b+1/a)).2
    have h4 := (lineCDF_mem hf b).1
    rw [add_sub_cancel_left, mul_one_div, div_le_iff₀ ha] at h2
    nlinarith
  obtain ⟨d, hd, h2⟩ := intermediate_value_Icc' hy (hT.h1.cont.mono fun x hx => hb.trans hx.1) ⟨h1, hab⟩
  exact ⟨d, hd.1, h2⟩

/-- **The end zone.** -/
theorem exists_zone (hκ : κ = ν^3) (hν : 0 < ν) (hs : 0 < s) (hb : c ≤ b) (hab : 4*ν*s ≤ f b) :
    ∃ d t, b ≤ d ∧ d ≤ t ∧ f d = 4*ν*s ∧ lineCDF f t = 1 - s^3/2 ∧
      ∀ u ≥ t, ∀ y ∈ Icc c d, lineCDF f u - lineCDF f y + s^3 ≤ f y*(u-y) := by
  have hf := hT.h1.density
  have hF := hT.falls
  obtain ⟨d, hd, h1⟩ := hT.exists_level hb (by positivity : 0 < 4*ν*s) hab
  obtain ⟨e, he, h2⟩ := hT.exists_level (hb.trans hd) (by positivity : 0 < 2*ν*s)
    (by rw [h1]; nlinarith [mul_pos hν hs])
  set w := s^2/(2*ν) with hw
  have hw0 : 0 < w := by positivity
  have hce : c ≤ e := hb.trans (hd.trans he)
  have h3 : ν*s ≤ f (e+2*w) := by
    have g1 := hT.step hce (show e ≤ e+2*w by linarith)
    have g2 : (e+2*w-e)*κ = (ν*s)^2 := by rw [hκ, hw]; field_simp; ring
    rw [g2] at g1
    have := abs_le_of_sq_le_sq g1 (by positivity)
    linarith [(abs_le.mp this).2]
  have h4 := hF.lo (e+w) (e+2*w) (by linarith) (by linarith)
  have h5 : s^3/2 ≤ f (e+2*w)*(e+2*w-(e+w)) := by
    calc s^3/2 = (ν*s)*w := by rw [hw]; field_simp
      _ ≤ f (e+2*w)*w := by gcongr
      _ = _ := by ring
  have h6 : lineCDF f (e+w) ≤ 1 - s^3/2 := by linarith [(lineCDF_mem hf (e+2*w)).2]
  obtain ⟨z, hz, h7⟩ := (((lineCDF_top hf).eventually_const_le
    (show 1 - s^3/2 < 1 by linarith [show 0 < s^3 by positivity])).and
      (eventually_ge_atTop (e+w))).exists
  obtain ⟨t, ht, h8⟩ := intermediate_value_Icc h7 (lineCDF_cont hf).continuousOn ⟨h6, hz⟩
  refine ⟨d, t, hd, by linarith [ht.1], h1, h8, fun u hu y hy => ?_⟩
  have hue : e+w ≤ u := ht.1.trans hu
  have g1 := hF.hi y d hy.1 hy.2
  have g2 := hF.hi d e (hb.trans hd) he
  have g3 := hF.hi e u hce (by linarith)
  have g4 : f d ≤ f y := hT.anti hy.1 (show c ≤ d from hb.trans hd) hy.2
  have g5 : s^3 ≤ (f d - f e)*(u-e) := by
    rw [h1, h2]
    calc s^3 = (4*ν*s-2*ν*s)*w := by rw [hw]; field_simp; ring
      _ ≤ _ := by gcongr; · linarith [mul_pos hν hs]
                  · linarith
  have g6 : 0 ≤ (f y - f d)*(u-d) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The integral of f² beyond u. -/
theorem beyond (hu : c ≤ d) (hdu : d ≤ u) :
    ∫⁻ x in Ici u, ENNReal.ofReal (f x^2) ≤ ENNReal.ofReal (f d*(1 - lineCDF f u)) := by
  have hf := hT.h1.density
  have h1 : ∫ x in Ioi u, f x = 1 - lineCDF f u := by
    rw [lineCDF, ← hf.total, ← integral_add_compl measurableSet_Iic hf.integrable, compl_Iic]; ring
  calc _ ≤ ∫⁻ x in Ici u, ENNReal.ofReal (f d) * ENNReal.ofReal (f x) := by
        refine setLIntegral_mono' measurableSet_Ici fun x hx => ?_
        rw [← ENNReal.ofReal_mul (hf.nonneg d), sq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hT.anti hu (show c ≤ x from hu.trans (hdu.trans hx)) (hdu.trans hx)) (hf.nonneg x))
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ioi_ae_eq_Ici.symm,
          ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg), h1,
          ← ENNReal.ofReal_mul (hf.nonneg d)]

end TailOf

/-- The level K of the end zone. -/
theorem level_avg (hh : 0 < h) {A : Set ℝ} (hA : ∀ᵐ x, x ∈ A) {R Q : ℝ → ℝ} {I g v : ℝ}
    (hI : 0 ≤ I)
    (hRQ : (∫⁻ x, ENNReal.ofReal (R x^2)) + ∫⁻ x, ENNReal.ofReal (Q x^2) ≤ ENNReal.ofReal I)
    (hRm : Measurable R)
    (hv : ∀ y ∈ Icc (d-h) d, y ∈ A → v ≤ g + R y + Q y) : v ≤ g + √(2/h*I) := by
  rcases le_or_gt v g with h1 | h1
  · linarith [Real.sqrt_nonneg (2/h*I)]
  have h2 : ENNReal.ofReal (h*(v-g)^2) ≤ ENNReal.ofReal (2*I) := by
    calc ENNReal.ofReal (h*(v-g)^2) = ∫⁻ x in Icc (d-h) d, ENNReal.ofReal ((v-g)^2) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; ring
      _ ≤ ∫⁻ x in Icc (d-h) d, 2*(ENNReal.ofReal (R x^2) + ENNReal.ofReal (Q x^2)) := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
          filter_upwards [hA] with x hx hxI
          have := hv x hxI hx
          rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_add (sq_nonneg _)
            (sq_nonneg _), ← ENNReal.ofReal_mul zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          have : (v-g)^2 ≤ (R x + Q x)^2 := by gcongr; linarith
          nlinarith [sq_nonneg (R x - Q x)]
      _ ≤ 2*((∫⁻ x, ENNReal.ofReal (R x^2)) + ∫⁻ x, ENNReal.ofReal (Q x^2)) := by
          rw [lintegral_const_mul' _ _ (by norm_num), ← lintegral_add_left (by fun_prop)]
          exact mul_le_mul_right (setLIntegral_le_lintegral _ _) 2
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul zero_le_two]; gcongr; norm_num
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have h4 : v-g ≤ √(2/h*I) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]; linarith
  linarith

end OracleCount.StringLine
