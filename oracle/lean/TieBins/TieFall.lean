module

public import TieBins.TieMin
import Mathlib.Tactic

/-!
# The densities

The mixture `1 - w + w s / ∫ s` of the uniform density with a steep Fermi function `s` at 1/16.
It is analytic and strictly decreasing, and it has all properties in `Drop`.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TieBins
open TameBins (Density IsDomain)

variable {k w q : ℝ}

/-- The Fermi function: a steep fall from 1 to 0 at 1/16. -/
def fall (k x : ℝ) : ℝ := (1 + Real.exp (k * (x - 1 / 16)))⁻¹

/-- Its integral from 0. -/
def fallInt (k y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, fall k x

/-- The mixture with the uniform density, as an analytic function on the line. -/
def mix (k w x : ℝ) : ℝ := 1 - w + w * (fall k x / fallInt k 1)

/-- Its integral from 0. -/
def mixInt (k w y : ℝ) : ℝ := (1 - w) * y + w * (fallInt k y / fallInt k 1)

/-- The density on [0,1]. -/
def dens (k w : ℝ) : ℝ → ℝ := (Icc 0 1).indicator (mix k w)

theorem fall_pos (k x : ℝ) : 0 < fall k x := by unfold fall; positivity

theorem fall_le (k x : ℝ) : fall k x ≤ 1 := by
  unfold fall; exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (k * (x - 1 / 16))])

theorem analytic_fall (k : ℝ) : AnalyticOnNhd ℝ (fall k) univ := fun x _ => by
  have : 1 + Real.exp (k * (x - 1 / 16)) ≠ 0 := by positivity
  unfold fall
  fun_prop (disch := assumption)

theorem continuous_fall (k : ℝ) : Continuous (fall k) :=
  continuousOn_univ.1 (analytic_fall k).continuousOn

theorem fall_anti (hk : 0 < k) : StrictAnti (fall k) := fun x y h => by
  unfold fall
  refine inv_strictAnti₀ (by positivity) ?_
  have : k * (x - 1 / 16) < k * (y - 1 / 16) := mul_lt_mul_of_pos_left (by linarith) hk
  linarith [Real.exp_lt_exp.2 this]

theorem hasDerivAt_fallInt (k y : ℝ) : HasDerivAt (fallInt k) (fall k y) y :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_fall k).intervalIntegrable _ _)
    ((continuous_fall k).stronglyMeasurableAtFilter _ _) (continuous_fall k).continuousAt

theorem continuous_fallInt (k : ℝ) : Continuous (fallInt k) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_fallInt k y).continuousAt

theorem fallInt_sub (k a b : ℝ) : ∫ x in a..b, fall k x = fallInt k b - fallInt k a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_fallInt k x)
    ((continuous_fall k).intervalIntegrable _ _)

theorem fallInt_mono (k : ℝ) : Monotone (fallInt k) := fun a b h => by
  have := intervalIntegral.integral_nonneg (μ := volume) h fun x _ => (fall_pos k x).le
  rw [fallInt_sub] at this; linarith

theorem fallInt_le {y : ℝ} (hy : 0 ≤ y) : fallInt k y ≤ y := by
  have := intervalIntegral.integral_mono_on (μ := volume) hy
    ((continuous_fall k).intervalIntegrable 0 y)
    (intervalIntegrable_const (c := (1 : ℝ))) fun x _ => fall_le k x
  simpa [fallInt] using this

/-- The integral of an exponential function. -/
theorem integral_exp_fall {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * (x - 1 / 16)) =
      Real.exp (c * (b - 1 / 16)) / c - Real.exp (c * (a - 1 / 16)) / c := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.exp (c * (x - 1 / 16)) / c) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x => Real.exp (c * (x - 1 / 16))).intervalIntegrable _ _)
  have h := ((((hasDerivAt_id x).sub_const (1 / 16)).const_mul c).exp).div_const c
  simpa [hc] using h

theorem fallInt_low (hk : 0 < k) : 1 / 16 - 1 / k ≤ fallInt k (1 / 16) := by
  have c : Continuous fun x => Real.exp (k * (x - 1 / 16)) := by fun_prop
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1 / 16) (by norm_num)
    ((continuous_const.sub c).intervalIntegrable _ _)
    ((continuous_fall k).intervalIntegrable _ _)
    (f := fun x => 1 - Real.exp (k * (x - 1 / 16))) fun x _ => by
      have h := Real.exp_pos (k * (x - 1 / 16))
      rw [fall, ← one_div, le_div_iff₀ (by positivity)]
      nlinarith
  rw [intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable _ _),
    integral_exp_fall hk.ne'] at h1
  have h2 : 0 < Real.exp (k * (0 - 1 / 16)) / k := by positivity
  simp only [sub_self, mul_zero, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_zero] at h1
  rw [fallInt]
  linarith

theorem fallInt_high (hk : 0 < k) : fallInt k 1 - fallInt k (1 / 16) ≤ 1 / k := by
  have c : Continuous fun x => Real.exp (-k * (x - 1 / 16)) := by fun_prop
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := 1 / 16) (b := 1) (by norm_num)
    ((continuous_fall k).intervalIntegrable _ _) (c.intervalIntegrable _ _) fun x _ => by
      rw [neg_mul, Real.exp_neg, fall]
      exact inv_anti₀ (by positivity) (by linarith)
  rw [fallInt_sub, integral_exp_fall (neg_ne_zero.2 hk.ne')] at h1
  have h2 : 0 < Real.exp (-k * (1 - 1 / 16)) / k := by positivity
  simp only [sub_self, mul_zero, Real.exp_zero, div_neg] at h1
  linarith

/-! ## The mixture -/

theorem analytic_mix (k w : ℝ) : AnalyticOnNhd ℝ (mix k w) univ := fun x hx =>
  analyticAt_const.add (analyticAt_const.mul ((analytic_fall k x hx).div_const))

theorem continuous_mix (k w : ℝ) : Continuous (mix k w) :=
  continuousOn_univ.1 (analytic_mix k w).continuousOn

theorem hasDerivAt_mixInt (k w y : ℝ) : HasDerivAt (mixInt k w) (mix k w y) y := by
  have := ((hasDerivAt_id y).const_mul (1 - w)).add
    (((hasDerivAt_fallInt k y).div_const (fallInt k 1)).const_mul w)
  rw [mul_one] at this
  exact this

theorem integral_mix (k w a b : ℝ) : ∫ x in a..b, mix k w x = mixInt k w b - mixInt k w a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_mixInt k w x)
    ((continuous_mix k w).intervalIntegrable _ _)

theorem continuous_mixInt (k : ℝ) : Continuous ↿(mixInt k) := by
  have : Continuous fun x : ℝ × ℝ => fallInt k x.2 := (continuous_fallInt k).comp continuous_snd
  simp only [Function.HasUncurry.uncurry, id, mixInt]
  fun_prop

/-- The parameters: `k` is large, compared to `1/q`. -/
structure Steep (k q : ℝ) : Prop where
  small : 0 < q ∧ q ≤ 1 / 2
  large : 1 / k ≤ q / 60000
  pos : 0 < k

namespace Steep
variable (h : Steep k q)
include h

theorem total : 1 / 32 ≤ fallInt k 1 := by
  linarith [fallInt_low h.pos, h.large, h.small.2, fallInt_mono k (by norm_num : (1 / 16 : ℝ) ≤ 1)]

theorem mix_anti (hw : 0 < w) : StrictAnti (mix k w) := fun x y hxy => by
  have h1 : 0 < fallInt k 1 := by linarith [h.total]
  have h2 := (div_lt_div_iff_of_pos_right h1).2 (fall_anti h.pos hxy)
  unfold mix
  linarith [mul_lt_mul_of_pos_left h2 hw]

theorem mix_pos (hw : 0 ≤ w) (hw1 : w < 1) (x : ℝ) : 0 < mix k w x := by
  have h1 : 0 < fallInt k 1 := by linarith [h.total]
  have h2 := mul_nonneg hw (div_pos (fall_pos k x) h1).le
  unfold mix
  linarith

theorem mixInt_one : mixInt k w 1 = 1 := by
  have h1 : fallInt k 1 ≠ 0 := by linarith [h.total]
  rw [mixInt, div_self h1]; ring

omit h in
theorem _root_.TieBins.mixInt_zero (k w : ℝ) : mixInt k w 0 = 0 := by simp [mixInt, fallInt]

omit h in
theorem _root_.TieBins.integral_dens (k w : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : ∫ x in a..b, dens k w x = mixInt k w b - mixInt k w a := by
  rw [← integral_mix]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  exact indicator_of_mem (⟨ha.trans hx.1, hx.2.trans hb⟩ : x ∈ Icc (0 : ℝ) 1) _

theorem density (hw : 0 ≤ w) (hw1 : w < 1) : Density (dens k w) where
  meas := (continuous_mix k w).measurable.indicator measurableSet_Icc
  nonneg := fun x => indicator_nonneg (fun x _ => (h.mix_pos hw hw1 x).le) x
  integrable := (integrable_indicator_iff measurableSet_Icc).2
    (continuous_mix k w).continuousOn.integrableOn_Icc
  total := by
    rw [dens, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_mix, h.mixInt_one, mixInt_zero,
      sub_zero]

omit h in
theorem _root_.TieBins.domain (k w : ℝ) : IsDomain (dens k w) (Icc 0 1) :=
  ⟨isClosed_Icc, ordConnected_Icc, fun _ hx => indicator_of_notMem hx _⟩

theorem dist (hw : 0 < w) : Dist (dens k w) (mixInt k w) where
  zero := mixInt_zero k w
  one := h.mixInt_one
  integral := fun a b ha hab hb => integral_dens k w ha hab hb
  chord := fun a x y _ hax hxy _ => by
    have i (a b : ℝ) := (continuous_mix k w).intervalIntegrable (μ := volume) a b
    have h1 := intervalIntegral.integral_mono_on hxy (i x y)
      (intervalIntegrable_const (c := mix k w x)) fun t ht => (h.mix_anti hw).antitone ht.1
    have h2 := intervalIntegral.integral_mono_on hax
      (intervalIntegrable_const (c := mix k w x)) (i a x) fun t ht => (h.mix_anti hw).antitone ht.2
    simp only [integral_mix, intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hax)
    have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hxy)
    linarith

theorem drop (hw : 0 < w) (hw1 : w < 1) (h1 : 1 - q / 2 - q / 40 ≤ mixInt k w (1 / 16))
    (h2 : mixInt k w (1 / 16) ≤ 1 - q / 2 + q / 40) :
    Drop (dens k w) (mixInt k w) q (1 - w) := by
  have t := h.total
  have t0 : 0 < fallInt k 1 := by linarith
  have l := h.large
  -- both errors, divided by the integral
  have e1 : (1 / 16 - fallInt k (1 / 16)) / fallInt k 1 ≤ q / 1700 := by
    rw [div_le_iff₀ t0]; nlinarith [fallInt_low h.pos, h.small.1]
  have e2 : (fallInt k 1 - fallInt k (1 / 16)) / fallInt k 1 ≤ q / 1700 := by
    rw [div_le_iff₀ t0]; nlinarith [fallInt_high h.pos, h.small.1]
  rw [sub_div] at e1 e2
  rw [div_self t0.ne'] at e2
  have q0 := h.small.1
  refine ⟨h.dist hw, h.small, by linarith, h1, h2, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · have a1 : fallInt k y / fallInt k 1 ≤ y / fallInt k 1 :=
      (div_le_div_iff_of_pos_right t0).2 (fallInt_le hy.1)
    have a2 := mul_le_mul_of_nonneg_left a1 hw.le
    have a3 : y / fallInt k 1 = 16 * (1 / 16 / fallInt k 1) * y := by ring
    have a4 : w * (1 / 16 / fallInt k 1 - fallInt k (1 / 16) / fallInt k 1) ≤ q / 1700 :=
      (mul_le_mul_of_nonneg_left e1 hw.le).trans (by nlinarith)
    have a5 := mul_le_mul_of_nonneg_right a4 hy.1
    have a6 := mul_nonneg q0.le hy.1
    rw [a3] at a2
    unfold mixInt
    nlinarith
  · have a1 : fallInt k y / fallInt k 1 ≤ 1 := (div_le_one t0).2 (fallInt_mono k hy.2)
    have := mul_le_mul_of_nonneg_left a1 hw.le
    unfold mixInt
    linarith
  · have := mul_le_mul_of_nonneg_left e2 hw.le
    have a4 : w * (q / 1700) ≤ q / 1700 := by nlinarith
    unfold mixInt
    linarith

/-- All values near `1 - q/2` occur at 1/16. -/
theorem exists_weight {g : ℝ} (h1 : 1 / 2 < g) (h2 : g ≤ 1 - q / 3) :
    0 < (g - 1 / 16) / (fallInt k (1 / 16) / fallInt k 1 - 1 / 16) ∧
      (g - 1 / 16) / (fallInt k (1 / 16) / fallInt k 1 - 1 / 16) < 1 ∧
      mixInt k ((g - 1 / 16) / (fallInt k (1 / 16) / fallInt k 1 - 1 / 16)) (1 / 16) = g := by
  have t := h.total
  have t0 : 0 < fallInt k 1 := by linarith
  have q0 := h.small.1
  have e2 : 1 - q / 1700 ≤ fallInt k (1 / 16) / fallInt k 1 := by
    rw [le_div_iff₀ t0]; nlinarith [fallInt_high h.pos, h.large]
  have e3 : 0 < fallInt k (1 / 16) / fallInt k 1 - 1 / 16 := by linarith [h.small.2]
  refine ⟨div_pos (by linarith) e3, (div_lt_one e3).2 (by linarith), ?_⟩
  rw [mixInt]
  linarith [div_mul_cancel₀ (g - 1 / 16) e3.ne']

end Steep

/-- **A density with a tie.** -/
theorem exists_density (hq : 0 < q ∧ q ≤ 1 / 2) : ∃ k w : ℝ, Steep k q ∧ 0 < w ∧ w < 1 ∧
    Drop (dens k w) (mixInt k w) q (1 - w) ∧ ∃ z₁ z₂ T : ℝ, (1 - q / 80) / 16 < z₁ ∧ z₁ < z₂ ∧
      z₂ < (1 + q / 80) / 16 ∧ two (mixInt k w) (1 - q) z₁ = T ∧ cost (mixInt k w) 1 0 z₂ = T ∧
      (∀ b ∈ near q, T ≤ two (mixInt k w) (1 - q) b) ∧
      ∀ y ∈ Icc ((1 - q / 80) / 16) 1, T ≤ cost (mixInt k w) 1 0 y := by
  obtain ⟨q0, q1⟩ := hq
  have h : Steep (60000 / q) q := ⟨⟨q0, q1⟩, by rw [one_div_div], by positivity⟩
  set k := 60000 / q
  obtain ⟨a1, a2, a3⟩ := h.exists_weight (g := 1 - q / 2 - q / 40) (by linarith) (by linarith)
  obtain ⟨b1, b2, b3⟩ := h.exists_weight (g := 1 - q / 2 + q / 40) (by linarith) (by linarith)
  set w₀ := (1 - q / 2 - q / 40 - 1 / 16) / (fallInt k (1 / 16) / fallInt k 1 - 1 / 16)
  set w₁ := (1 - q / 2 + q / 40 - 1 / 16) / (fallInt k (1 / 16) / fallInt k 1 - 1 / 16)
  have c : 0 < fallInt k (1 / 16) / fallInt k 1 - 1 / 16 := by
    by_contra! hc
    exact absurd a1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) hc))
  have hw : w₀ ≤ w₁ := (div_le_div_iff_of_pos_right c).2 (by linarith)
  have mono {x y : ℝ} (hxy : x ≤ y) : mixInt k x (1 / 16) ≤ mixInt k y (1 / 16) := by
    have := mul_le_mul_of_nonneg_right hxy c.le
    unfold mixInt; linarith
  have hd (w) (hw : w ∈ Icc w₀ w₁) : Drop (dens k w) (mixInt k w) q (1 - w) :=
    h.drop (a1.trans_le hw.1) (hw.2.trans_lt b2) (a3 ▸ mono hw.1) (b3 ▸ mono hw.2)
  obtain ⟨w, hwI, z⟩ := exists_tie (q := q) (f := mix k) (v := fun w => 1 - w) hw
    (continuous_mixInt k) hd a3 b3 fun w hw y _ =>
      ⟨hasDerivAt_mixInt k w y, h.mix_pos (a1.le.trans hw.1) (hw.2.trans_lt b2) y⟩
  exact ⟨k, w, h, a1.trans_le hwI.1, hwI.2.trans_lt b2, hd w hwI, z⟩

end TieBins
