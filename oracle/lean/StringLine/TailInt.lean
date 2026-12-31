module

public import StringLine.TailHist

/-! # The loss in a tail, for every sample

`tail_loss`: the integral of (T - f)² over [b,∞), for the slope and the histogram T, is at most a
constant times the sum of the bias, the noise, ε²/(b-c) and εK, plus the integral of f² beyond the
last observation. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {m : ℕ} {a b ε h l u x y z p c d K : ℝ} {L U S s H F f R Q : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
  {t w : ℕ → ℝ} {A : Set ℝ}

theorem inv_sq (ha : 0 < a) : ∫⁻ y, (Ici a).indicator (fun y => ENNReal.ofReal ((1/y)^2)) y =
    ENNReal.ofReal (1/a) := by
  have e (y : ℝ) (hy : y ∈ Ioi a) : (1/y)^2 = y^(-2:ℝ) := by
    have hy0 : 0 < y := ha.trans hy
    rw [Real.rpow_neg hy0.le, Real.rpow_two, one_div, inv_pow]
  rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun y => ENNReal.ofReal (y^(-2:ℝ)))
      fun y hy => by simp only [e y hy],
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) ha)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy =>
        Real.rpow_nonneg (ha.trans hy).le _)),
    integral_Ioi_rpow_of_lt (by norm_num) ha]
  congr 1
  rw [show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]; field_simp

/-- The part of ε/(x-c). -/
theorem left_part (hb : c < b) :
    ∫⁻ x in Ici b, ENNReal.ofReal ((ε/(x-c))^2) = ENNReal.ofReal (ε^2/(b-c)) := by
  have h1 := inv_sq (sub_pos.mpr hb)
  rw [← lintegral_sub_right_eq_self _ c] at h1
  rw [← lintegral_indicator measurableSet_Ici]
  have e (x : ℝ) : (Ici b).indicator (fun x => ENNReal.ofReal ((ε/(x-c))^2)) x =
      ENNReal.ofReal (ε^2)*(Ici (b-c)).indicator (fun y => ENNReal.ofReal ((1/y)^2)) (x-c) := by
    by_cases hx : x ∈ Ici b
    · rw [indicator_of_mem hx, indicator_of_mem (by simpa using hx), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem (by simpa using hx), mul_zero]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The bound in the end zone. -/
def zone (ε d u K x : ℝ) : ℝ := if d ≤ x ∧ x < u then min K (2*ε/(u-x)) else 0

theorem zone_measurable (ε d u K : ℝ) : Measurable (zone ε d u K) :=
  Measurable.ite (measurableSet_Ici.inter measurableSet_Iio)
    (measurable_const.min (measurable_const.div (measurable_const.sub measurable_id))) measurable_const

theorem zone_nonneg (hK : 0 ≤ K) (hε : 0 ≤ ε) : 0 ≤ zone ε d u K x := by
  unfold zone
  split_ifs with h
  · exact le_min hK (div_nonneg (by linarith) (by linarith [h.2]))
  · exact le_rfl

theorem zone_part (hK : 0 ≤ K) (hε : 0 < ε) :
    ∫⁻ x, ENNReal.ofReal (zone ε d u K x ^ 2) ≤ ENNReal.ofReal (4*(ε*K)) := by
  rcases hK.eq_or_lt with rfl | hK
  · have : ∀ x, zone ε d u 0 x = 0 := fun x => by
      unfold zone
      split_ifs with h
      · exact min_eq_left (div_nonneg (by linarith) (by linarith [h.2]))
      · rfl
    simp [this]
  set r := 2*ε/K with hr
  have hr0 : 0 < r := by positivity
  let φ : ℝ → ℝ≥0∞ := fun y => (Ioc 0 r).indicator (fun _ => ENNReal.ofReal (K^2)) y +
    ENNReal.ofReal (4*ε^2)*(Ici r).indicator (fun y => ENNReal.ofReal ((1/y)^2)) y
  have h1 (x : ℝ) : ENNReal.ofReal (zone ε d u K x ^ 2) ≤ φ (u-x) := by
    unfold zone
    split_ifs with h
    swap
    · simp
    have hy : 0 < u-x := by linarith [h.2]
    have h2 : 0 ≤ 2*ε/(u-x) := by positivity
    rcases le_or_gt (u-x) r with h3 | h3
    · refine le_add_right ?_
      rw [indicator_of_mem (show u-x ∈ Ioc 0 r from ⟨hy, h3⟩)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := min_le_left K (2*ε/(u-x))
      gcongr
    · refine le_add_left ?_
      rw [indicator_of_mem (show u-x ∈ Ici r from h3.le), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := min_le_right K (2*ε/(u-x))
      calc min K (2*ε/(u-x))^2 ≤ (2*ε/(u-x))^2 := by gcongr
        _ = _ := by ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_sub_left_eq_self φ u,
    lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, inv_sq hr0,
    lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hr]; field_simp; ring

/-- The square of a sum of six terms. -/
theorem six_sq (a b c d e g : ℝ) :
    (a+b+c+d+e+g)^2 ≤ 6*(a^2+b^2+c^2+d^2+e^2+g^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d), sq_nonneg (a-e), sq_nonneg (a-g),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (b-e), sq_nonneg (b-g), sq_nonneg (c-d),
    sq_nonneg (c-e), sq_nonneg (c-g), sq_nonneg (d-e), sq_nonneg (d-g), sq_nonneg (e-g)]

namespace Drawn
variable (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
  (hf : Falls f F c) (hl : l ≤ c) (hh : 0 < h) (hZ : ZoneAt f F ε h c d u K A R Q)
include hD hE hf hl hh hZ

/-- The histogram against the slope. -/
theorem hist_tail : ∃ W : ℝ → ℝ, Measurable W ∧ (∀ x, 0 ≤ W x) ∧
    ∫⁻ x, ENNReal.ofReal (W x^2) ≤ ENNReal.ofReal (2*(ε*K)) ∧
    ∀ x ∈ Ioo c u, x ∈ A → |H x - s x| ≤ 10*R x + 2*Q x + 8*(ε/(x-c)) + W x := by
  classical
  have hK := (hf.nonneg _).trans (hZ.level hE.R0 hE.Q0)
  have hε := hE.pos
  obtain ⟨k, hk⟩ : ∃ k, k+1 = m := ⟨m-1, by have := hD.taut.pos; omega⟩
  have ha := hD.len_pos (i := k) (by omega)
  set a := t (k+1) - t k with haa
  have hg : 0 < ε/a := by positivity
  let P := (ε/a)^2*a ≤ 2*(ε*K)
  refine ⟨fun x => if P then (Ico (t k) (t (k+1))).indicator (fun _ => ε/a) x else 0, ?_, fun x => ?_,
    ?_, fun x hx hA => ?_⟩
  · by_cases h1 : P
    · simp only [h1, ite_true]; exact measurable_const.indicator measurableSet_Ico
    · simp only [h1, ite_false]; exact measurable_const
  · simp only
    split_ifs
    · exact indicator_nonneg (fun _ _ => hg.le) x
    · exact le_rfl
  · by_cases h1 : P
    · simp only [h1, ite_true]
      have e (x : ℝ) : ENNReal.ofReal ((Ico (t k) (t (k+1))).indicator (fun _ => ε/a) x ^ 2) =
          (Ico (t k) (t (k+1))).indicator (fun _ => ENNReal.ofReal ((ε/a)^2)) x := by
        by_cases hx : x ∈ Ico (t k) (t (k+1))
        · rw [indicator_of_mem hx, indicator_of_mem hx]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
      simp only [e]
      rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h1
    · simp [h1]
  · have hR := hE.R0 x
    have hQ := hE.Q0 x
    have hxc : 0 < x-c := by linarith [hx.1]
    have hq : 0 ≤ ε/(x-c) := by positivity
    have hW : 0 ≤ (if P then (Ico (t k) (t (k+1))).indicator (fun _ => ε/a) x else 0) := by
      split_ifs
      · exact indicator_nonneg (fun _ _ => hg.le) x
      · exact le_rfl
    obtain ⟨i, hi, hxi⟩ := hD.bin (x := x) ⟨hl.trans hx.1.le, hx.2⟩
    rw [hD.slope i hi x hxi, hD.hist i hi x hxi, add_sub_cancel_left]
    rcases hD.hist_excess hE hf hl hi hxi hx.1 hA with h1 | ⟨h1, h2, h3, h4⟩
    · rw [mul_div_assoc] at h1; linarith
    · obtain rfl : i = k := by omega
      rw [h4]
      rcases hD.last_bin hE hf hl hh hZ h1 h2 h3 with h5 | h5
      · beta_reduce
        rw [ite_eq_left (show P from h5), indicator_of_mem hxi]; linarith
      · have h6 := h5 x hxi hA
        have h7 : ε/a ≤ 2*(R x + Q x) := by
          refine (pow_le_pow_iff_left₀ hg.le (by positivity) two_ne_zero).mp ?_
          linarith
        beta_reduce; linarith

/-- **The loss in the tail**, for every sample. -/
theorem tail_loss (hb : c+h ≤ b) (hAe : ∀ᵐ x, x ∈ A) (hfm : Measurable f) (hRm : Measurable R)
    (hQm : Measurable Q) {T : ℝ → ℝ} (hT : T = s ∨ T = H) :
    ∫⁻ x in Ici b, ENNReal.ofReal ((T x - f x)^2) ≤ 726 *
      ((∫⁻ x in Ici b, ENNReal.ofReal ((f (x-h) - f (x+h))^2)) + (∫⁻ x, ENNReal.ofReal (R x^2)) +
        (∫⁻ x, ENNReal.ofReal (Q x^2)) + ENNReal.ofReal (ε^2/(b-c)) + ENNReal.ofReal (6*(ε*K))) +
      ∫⁻ x in Ici u, ENNReal.ofReal (f x^2) := by
  obtain ⟨W, hW1, hW2, hW3, hW4⟩ := hD.hist_tail hE hf hl hh hZ
  have hK := (hf.nonneg _).trans (hZ.level hE.R0 hE.Q0)
  have hε := hE.pos
  let D := fun x => f (x-h) - f (x+h)
  let q := fun x => ε/(x-c)
  let V := zone ε d u K
  have hpt : ∀ᵐ x ∂volume.restrict (Ici b), ENNReal.ofReal ((T x - f x)^2) ≤
      726*(ENNReal.ofReal (D x^2) + ENNReal.ofReal (R x^2) + ENNReal.ofReal (Q x^2) +
        ENNReal.ofReal (q x^2) + (ENNReal.ofReal (V x^2) + ENNReal.ofReal (W x^2))) +
      (Ici u).indicator (fun x => ENNReal.ofReal (f x^2)) x := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [hAe] with x hA hx
    have hxb : b ≤ x := hx
    rcases le_or_gt u x with hxu | hxu
    · refine le_add_left ?_
      have h1 : x ∉ Ico l u := fun h1 => h1.2.not_ge hxu
      have h2 : T x = 0 := by
        rcases hT with rfl | rfl
        · exact hD.slope_out x h1
        · exact hD.hist_out x h1
      rw [indicator_of_mem (show x ∈ Ici u from hxu), h2, zero_sub, neg_sq]
    · refine le_add_right ?_
      have hxc : c < x := by linarith
      have hR := hE.R0 x
      have hQ := hE.Q0 x
      have hq : 0 ≤ q x := div_nonneg hε.le (by linarith)
      have hV : 0 ≤ V x := zone_nonneg hK hε.le
      have hD0 : 0 ≤ D x := sub_nonneg.mpr (hf.anti (by exact (by linarith : c ≤ x-h))
        (by exact (by linarith : c ≤ x+h)) (by linarith))
      have g1 := hD.slope_lower hE hf hl hh ⟨hxc, hxu⟩ hA
      have g2 := hD.zone_upper hE hf hl hh hZ (by linarith) hxu hA
      have g3 := hW4 x ⟨hxc, hxu⟩ hA
      have g4 : f x ≤ f (x-h) := hf.anti (by exact (by linarith : c ≤ x-h)) hxc.le (by linarith)
      have g5 : f (x+h) ≤ f x := hf.anti hxc.le (by exact (by linarith : c ≤ x+h)) (by linarith)
      have g6 : (if d ≤ x then min K (2*ε/(u-x)) else 0) = V x := by simp only [V, zone, hxu, and_true]
      rw [g6] at g2
      rw [mul_div_assoc] at g1
      have g7 : |s x - f x| ≤ D x + R x + Q x + 2*q x + V x := by
        rw [abs_le]; constructor <;> simp only [D, q] at * <;> linarith
      have g8 : |T x - f x| ≤ 11*(D x + R x + Q x + q x + V x + W x) := by
        have hW := hW2 x
        rcases hT with rfl | rfl
        · refine g7.trans ?_; linarith
        · calc |T x - f x| ≤ |T x - s x| + |s x - f x| := abs_sub_le _ _ _
            _ ≤ _ := by simp only [q] at *; linarith
      have g9 : (T x - f x)^2 ≤ 726*(D x^2+R x^2+Q x^2+q x^2+(V x^2+W x^2)) := by
        rw [← sq_abs]
        calc |T x - f x|^2 ≤ (11*(D x + R x + Q x + q x + V x + W x))^2 := by gcongr
          _ ≤ _ := by linarith [six_sq (D x) (R x) (Q x) (q x) (V x) (W x)]
      refine (ENNReal.ofReal_le_ofReal g9).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add,
        ENNReal.ofReal_add, ENNReal.ofReal_add] <;> first | positivity | norm_num
  have mD : Measurable fun x => ENNReal.ofReal (D x^2) := by fun_prop
  have mR : Measurable fun x => ENNReal.ofReal (R x^2) := by fun_prop
  have mQ : Measurable fun x => ENNReal.ofReal (Q x^2) := by fun_prop
  have mq : Measurable fun x => ENNReal.ofReal (q x^2) := by fun_prop
  have mV : Measurable fun x => ENNReal.ofReal (V x^2) :=
    ((zone_measurable _ _ _ _).pow_const 2).ennreal_ofReal
  have mW : Measurable fun x => ENNReal.ofReal (W x^2) := by fun_prop
  have mVW : Measurable fun x => ENNReal.ofReal (V x^2) + ENNReal.ofReal (W x^2) := mV.add mW
  have mf : Measurable fun x => ENNReal.ofReal (f x^2) := by fun_prop
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ (mf.indicator measurableSet_Ici), lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_right _ mVW, lintegral_add_right _ mq, lintegral_add_right _ mQ,
    lintegral_add_right _ mR, lintegral_add_right _ mW, left_part (by linarith)]
  refine add_le_add (mul_le_mul_right (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (setLIntegral_le_lintegral _ _)) (setLIntegral_le_lintegral _ _)) le_rfl) ?_) _) ?_
  · refine (add_le_add ((setLIntegral_le_lintegral _ _).trans (zone_part hK hε))
      ((setLIntegral_le_lintegral _ _).trans hW3)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_indicator measurableSet_Ici]

end Drawn
end OracleCount.StringLine
