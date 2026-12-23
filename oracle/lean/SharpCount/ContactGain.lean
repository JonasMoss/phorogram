module

public import SharpCount.Basic
public import H1Counts.Split
import Mathlib.Tactic

/-! # The gain at a contact

Lemma 7. The pilot g is any continuous function with g' as derivative almost everywhere, so
`Dens.chord_slope` is repeated here without the conditions of a density. If the two counts agree
at x and no observation is close to x on the right side of x, a knot near x lowers the loss of the
bin by a fixed multiple of n⁻³. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {g g' : ℝ → ℝ} {a l r t x y v : ℝ}

/-! ### The chord of an integral function -/

theorem linear_error (hi : ∀ s t, IntervalIntegrable g' volume s t)
    (hg : ∀ s t, g t - g s = ∫ z in s..t, g' z) (a : ℝ) (hlx : l ≤ x) :
    |g x - g l - a*(x-l)| ≤ ∫ z in l..x, |g' z - a| := by
  have : g x - g l - a*(x-l) = ∫ z in l..x, (g' z - a) := by
    rw [intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const, ← hg,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [this]
  exact intervalIntegral.abs_integral_le_integral_abs hlx

theorem affine_integral (hc : Continuous g) (a c l r t : ℝ) :
    (∫ z in l..r, (g z - c - a*(z-t))) =
      prim g r - prim g l - c*(r-l) - a*((r-t)^2-(l-t)^2)/2 := by
  have h1 : (∫ z in l..r, a*(z-t)) = a*((r-t)^2-(l-t)^2)/2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x => x)]
    simp; ring
  have h2 : (∫ z in l..r, (g z - c - a*(z-t))) =
      (∫ z in l..r, (g z - c)) - ∫ z in l..r, a*(z-t) :=
    intervalIntegral.integral_sub ((hc.sub continuous_const).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun z : ℝ => a*(z-t)).intervalIntegrable _ _)
  rw [h2, h1, intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    ← prim_sub hc, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The chord deviation is that of a line of slope a, up to the mean error of g'. -/
theorem chord_near (hc : Continuous g) (hi : ∀ s t, IntervalIntegrable g' volume s t)
    (hg : ∀ s t, g t - g s = ∫ z in s..t, g' z) (a : ℝ) (hlt : l < t) (htr : t < r) :
    |chordDev g l t r - a*((t-l)*(r-t))/2| ≤
      (t-l)*(r-t)/(r-l) * ∫ z in l..r, |g' z - a| := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  have hd (u w : ℝ) : IntervalIntegrable (fun z => |g' z - a|) volume u w :=
    ((hi u w).sub intervalIntegrable_const).abs
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := t)
    (C := ∫ z in l..t, |g' z - a|) (f := fun z => g z - g t - a*(z-t)) (fun z hz => by
      rw [uIoc_of_le hlt.le] at hz
      have h2 : g z - g t - a*(z-t) = -(g t - g z - a*(t-z)) := by ring
      rw [h2, norm_neg, Real.norm_eq_abs]
      refine (linear_error hi hg a hz.2).trans ?_
      exact intervalIntegral.integral_mono_interval hz.1.le hz.2 le_rfl
        (Eventually.of_forall fun _ => abs_nonneg _) (hd _ _))
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := r)
    (C := ∫ z in t..r, |g' z - a|) (f := fun z => g z - g t - a*(z-t)) (fun z hz => by
      rw [uIoc_of_le htr.le] at hz
      rw [Real.norm_eq_abs]
      refine (linear_error hi hg a hz.1.le).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hz.1.le hz.2
        (Eventually.of_forall fun _ => abs_nonneg _) (hd _ _))
  rw [affine_integral hc, Real.norm_eq_abs, abs_of_pos ha] at h1
  rw [affine_integral hc, Real.norm_eq_abs, abs_of_pos hb] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd l t) (hd t r)]
  have h3 : chordDev g l t r - a*((t-l)*(r-t))/2 =
      ((t-l)*(prim g r - prim g t - g t*(r-t) - a*((r-t)^2-(t-t)^2)/2) -
       (r-t)*(prim g t - prim g l - g t*(t-l) - a*((t-t)^2-(l-t)^2)/2))/(r-l) := by
    unfold chordDev; field_simp; ring
  rw [h3, abs_div, abs_of_pos hw, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hw.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  have h4 := mul_le_mul_of_nonneg_left h1 hb.le
  have h5 := mul_le_mul_of_nonneg_left h2 ha.le
  linarith

/-- A small count error with the sign of a gives a profitable split. -/
theorem gain_small (hc : Continuous g) (hi : ∀ s t, IntervalIntegrable g' volume s t)
    (hg : ∀ s t, g t - g s = ∫ z in s..t, g' z)
    (hn : (∫ z in l..r, |g' z - a|) ≤ |a|/4*(r-l)) (hlt : l < t) (htr : t < r)
    (hv : 0 ≤ v) (hs : v ≤ |a| * ((t-l)*(r-t))/4)
    (hz : (0 ≤ a ∧ fittedCDF X l r t - leftCDF X t = v) ∨
      (a ≤ 0 ∧ fittedCDF X l r t - leftCDF X t = -v)) :
    (r-l)*v * |a|/4 ≤ binLossOf g X l r - binLossOf g X l t - binLossOf g X t r := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  have hP : 0 < (t-l)*(r-t) := mul_pos ha hb
  have h0 : |chordDev g l t r - a*((t-l)*(r-t))/2| ≤ |a| * ((t-l)*(r-t))/4 := by
    refine (chord_near hc hi hg a hlt htr).trans ?_
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
    field_simp
  have h1 := abs_le.mp h0
  rw [bin_gain hc hlt htr, le_div_iff₀ hP]
  set L := chordDev g l t r
  set P := (t-l)*(r-t)
  rcases hz with ⟨ha0, hz⟩ | ⟨ha0, hz⟩
  · rw [hz]
    rw [abs_of_nonneg ha0] at *
    have key : a*P/4 ≤ 2*L-v := by linarith [h1.1]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hv) hw.le
    linarith
  · rw [hz]
    rw [abs_of_nonpos ha0] at *
    have key : -a*P/4 ≤ -(2*L)-v := by linarith [h1.2]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hv) hw.le
    linarith

/-! ### The gain -/

/-- The left count does not change over an interval without observations. -/
theorem leftCDF_eq (hxy : x ≤ y) (h : ∀ i, X i ∉ Ico x y) : leftCDF X x = leftCDF X y := by
  unfold leftCDF
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine propext ⟨fun h1 => h1.trans_le hxy, fun h1 => ?_⟩
  by_contra h2
  exact h i ⟨not_lt.mp h2, h1⟩

/-- **Lemma 7.** Gain at a contact x. -/
theorem contact_gain {c M β : ℝ} (hc : 0 < c) (hM : 0 < M) (hβ : 0 < β) (_hβ1 : β < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (g g' : ℝ → ℝ) (a l x r h : ℝ),
      Continuous g → (∀ s t, IntervalIntegrable g' volume s t) →
      (∀ s t, g t - g s = ∫ z in s..t, g' z) →
      c ≤ |a| → (∫ z in l..r, |g' z - a|) ≤ |a|/4 * (r-l) → l < x → x < r →
      0 < h → h ≤ M → sampleMass X l x = h*(x-l) → sampleMass X x r = h*(r-x) →
      (0 < a → ∀ i, X i ∉ Ico x (x + β/(n*h))) →
      (a < 0 → ∀ i, X i ∉ Ico (x - β/(n*h)) x) →
      ∃ y ∈ Ioo l r, c₁ / (n:ℝ)^3 ≤
        binLossOf g X l r - binLossOf g X l y - binLossOf g X y r := by
  obtain ⟨κ, hκ, k1, k2, k3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ β ∧ κ ≤ 1/2 ∧ κ ≤ c/(16*M^2) :=
    ⟨min β (min (1/2) (c/(16*M^2))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨c*κ/(2*M), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1 X g g' a l x r h hg hi hf hca hsl hlx hxr hh
    hhM m1 m2 o1 o2
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  have hnh : 0 < n*h := by positivity
  have w1 := sub_pos.mpr hlx
  have w2 := sub_pos.mpr hxr
  -- both sides hold an observation, so x is not close to the ends
  have d1 : 1/(n*h) ≤ x-l := by
    have := sampleMass_lower (X := X) hn1 (by rw [m1]; positivity : 0 < sampleMass X l x)
    rw [m1] at this
    rw [div_le_iff₀ hnh]; linarith
  have d2 : 1/(n*h) ≤ r-x := by
    have := sampleMass_lower (X := X) hn1 (by rw [m2]; positivity : 0 < sampleMass X x r)
    rw [m2] at this
    rw [div_le_iff₀ hnh]; linarith
  have hM' : 1/(n*M) ≤ 1/(n*h) := by gcongr
  let s := κ/(n^2*h)
  have hs : 0 < s := by positivity
  have hs1 : s ≤ κ/(n*h) := by
    refine div_le_div_of_nonneg_left hκ.le hnh ?_
    nlinarith
  have hsβ : s ≤ β/(n*h) := hs1.trans (div_le_div_of_nonneg_right k1 hnh.le)
  have hs2 : s ≤ 1/(n*h)/2 := by
    refine hs1.trans ?_
    rw [div_div, div_le_div_iff₀ hnh (by positivity)]; nlinarith
  have hhs : h*s = κ/n^2 := by simp only [s]; field_simp
  -- the fitted count of the bin
  have hheight : sampleHeight X l r = h := by
    rw [sampleHeight, ← sampleMass_split X hlx.le hxr.le, m1, m2, div_eq_iff (by linarith)]
    ring
  have hfit (y : ℝ) : fittedCDF X l r y = leftCDF X x + (y-x)*h := by
    rw [sampleMass_eq X hlx.le] at m1
    rw [fittedCDF, hheight]; linear_combination -m1
  have hsmall {y : ℝ} (e1 : 1/(n*h)/2 ≤ y-l) (e2 : 1/(n*h)/2 ≤ r-y) :
      h*s ≤ |a| * ((y-l)*(r-y))/4 := by
    have e3 : (1/(n*M)/2)*(1/(n*M)/2) ≤ (y-l)*(r-y) :=
      mul_le_mul (by linarith) (by linarith) (by positivity)
        ((by positivity : 0 ≤ 1/(n*h)/2).trans e1)
    rw [hhs]
    calc κ/n^2 ≤ c/(16*M^2)/n^2 := by gcongr
      _ = c*((1/(n*M)/2)*(1/(n*M)/2))/4 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hfinal : c*κ/(2*M)/(n:ℝ)^3 ≤ (r-l)*(h*s) * |a|/4 := by
    have e1 : 2*(1/(n*M)) ≤ r-l := by linarith
    have e2 : 0 ≤ r-l := by linarith
    rw [hhs]
    calc c*κ/(2*M)/(n:ℝ)^3 = 2*(1/(n*M))*(κ/n^2)*c/4 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hgain := fun y => gain_small (X := X) (a := a) (l := l) (r := r) (t := y) (v := h*s)
    hg hi hf hsl
  rcases lt_or_ge 0 a with ha | ha
  · have e1 : 1/(n*h)/2 ≤ x+s-l := by linarith [(by positivity : 0 < 1/(n*h))]
    have e2 : 1/(n*h)/2 ≤ r-(x+s) := by linarith
    have e0 : (0:ℝ) < 1/(n*h)/2 := by positivity
    refine ⟨x+s, ⟨by linarith, by linarith⟩, hfinal.trans (hgain (x+s) (by linarith)
      (by linarith) (by positivity) (hsmall e1 e2) (Or.inl ⟨ha.le, ?_⟩))⟩
    rw [hfit, ← leftCDF_eq (X := X) (show x ≤ x+s by linarith) fun i h' =>
      o1 ha i ⟨h'.1, h'.2.trans_le (by linarith)⟩]
    ring
  · have ha : a < 0 := ha.lt_of_ne fun h0 => by rw [h0, abs_zero] at hca; linarith
    have e1 : 1/(n*h)/2 ≤ x-s-l := by linarith
    have e2 : 1/(n*h)/2 ≤ r-(x-s) := by linarith [(by positivity : 0 < 1/(n*h))]
    have e0 : (0:ℝ) < 1/(n*h)/2 := by positivity
    refine ⟨x-s, ⟨by linarith, by linarith⟩, hfinal.trans (hgain (x-s) (by linarith)
      (by linarith) (by positivity) (hsmall e1 e2) (Or.inr ⟨ha.le, ?_⟩))⟩
    rw [hfit, leftCDF_eq (X := X) (show x-s ≤ x by linarith) fun i h' =>
      o2 ha i ⟨(by linarith : x - β/(n*h) ≤ x-s).trans h'.1, h'.2⟩]
    ring

end OracleCount.SharpCount
