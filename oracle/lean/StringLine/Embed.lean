module

public import TautString.Basic
public import LineUpper.Transport
public import H1Counts.Public

/-! # A density on [0,1] that is f on a window

Let f be a density on the line, positive at the ends of [p,q] and in H¹(p,q). The increasing map
`push` keeps [p,q] and moves the mass outside to two intervals next to it, where the new density
is constant (`flat`). After scaling this is a density in H¹[0,1] (`unitDens_h1`), and a sample from f
is mapped to a sample from it (`unitMap_law`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {f γ φ g : ℝ → ℝ} {p q x y s t : ℝ}

/-! ### A map that matches two distribution functions carries one law to the other -/

theorem cdf_le (hf : SquareDensity f) (hs : 0 ≤ s) :
    tailLaw f {x | lineCDF f x ≤ s} ≤ ENNReal.ofReal s := by
  have := hf.prob
  rcases le_or_gt 1 s with h1 | h1
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
  rcases hs.eq_or_lt with rfl | h0
  · rw [ENNReal.ofReal_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    let e : ℝ := min ε (1/2)
    have he : 0 < e := lt_min (by exact_mod_cast hε) (by norm_num)
    calc _ ≤ tailLaw f {x | lineCDF f x ≤ e} := measure_mono fun x hx => le_trans hx he.le
      _ = ENNReal.ofReal e := lineCDF_uniform hf he ((min_le_right _ _).trans_lt (by norm_num))
      _ ≤ ε := by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · exact (lineCDF_uniform hf h0 h1).le

theorem cdf_lt (hf : SquareDensity f) (hs : s ≤ 1) :
    ENNReal.ofReal s ≤ tailLaw f {x | lineCDF f x < s} := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  rcases le_or_gt s ε with h1 | h1
  · refine le_add_left ?_
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h1
  calc ENNReal.ofReal s ≤ ENNReal.ofReal (s-ε) + ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) hε'.le]; simp
    _ ≤ tailLaw f {x | lineCDF f x < s} + ε := by
        rw [ENNReal.ofReal_coe_nnreal]
        gcongr
        rw [← lineCDF_uniform hf (by linarith : 0 < s-ε) (by linarith)]
        exact measure_mono fun x (hx : _ ≤ _) => show _ < _ by linarith

/-- **The law of a matching map.** The density φ may have zeros. -/
theorem law_of_prim (hf : SquareDensity f) (hD : Dens φ g) {M : ℝ → ℝ} (hM : Measurable M)
    (h01 : ∀ x, M x ∈ Icc (0:ℝ) 1) (h : ∀ x, prim φ (M x) = lineCDF f x) :
    (tailLaw f).map M = densLaw φ := by
  have := hf.prob
  have := hD.prob
  have : IsProbabilityMeasure ((tailLaw f).map M) :=
    ⟨by rw [Measure.map_apply hM MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlaw (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : densLaw φ (Iic t) = ENNReal.ofReal (prim φ t) := by
    rw [densLaw, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Iic t ∩ Ioc 0 1 = Ioc 0 t by ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor
                                        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
                                        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2⟩,
      prim, intervalIntegral.integral_of_le ht.1,
      ofReal_integral_eq_lintegral_ofReal ((hD.cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (ae_of_all _ hD.nonneg)]
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hM measurableSet_Iic]
  rcases lt_or_ge t 0 with h0 | h0
  · have e1 : M ⁻¹' Iic t = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact h0.trans_le (h01 x).1
    have e2 : densLaw φ (Iic t) ≤ densLaw φ (Iic 0) := measure_mono (Iic_subset_Iic.mpr h0.le)
    rw [hlaw 0 ⟨le_rfl, zero_le_one⟩, prim_zero, ENNReal.ofReal_zero] at e2
    rw [e1, measure_empty, le_antisymm e2 zero_le]
  rcases le_or_gt 1 t with h1 | h1
  · have e1 : M ⁻¹' Iic t = univ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact (h01 x).2.trans h1
    have e2 : densLaw φ (Iic 1) ≤ densLaw φ (Iic t) := measure_mono (Iic_subset_Iic.mpr h1)
    rw [hlaw 1 ⟨zero_le_one, le_rfl⟩, hD.prim_one, ENNReal.ofReal_one] at e2
    rw [e1, measure_univ, le_antisymm prob_le_one e2]
  · rw [hlaw t ⟨h0, h1.le⟩]
    have h2 : 0 ≤ prim φ t := prim_zero (f := φ) ▸ hD.mono h0
    have h3 : prim φ t ≤ 1 := hD.prim_one ▸ hD.mono h1.le
    have h4 : M ⁻¹' Iic t ⊆ {x | lineCDF f x ≤ prim φ t} := fun x hx => by
      have hx : M x ≤ t := hx
      show lineCDF f x ≤ prim φ t
      rw [← h x]; exact hD.mono hx
    have h5 : {x | lineCDF f x < prim φ t} ⊆ M ⁻¹' Iic t := fun x hx => by
      have hx : lineCDF f x < prim φ t := hx
      show M x ≤ t
      by_contra! h4
      rw [← h x] at hx
      exact (hD.mono h4.le).not_gt hx
    exact le_antisymm ((measure_mono h4).trans (cdf_le hf h2)) ((cdf_lt hf h3).trans (measure_mono h5))

/-! ### The window -/

/-- f is a density on the line, positive at p and q, and an integral of γ ∈ L² on [p,q]. -/
structure Core (f γ : ℝ → ℝ) (p q : ℝ) : Prop where
  dens : SquareDensity f
  lt : p < q
  left : 0 < f p
  right : 0 < f q
  int : IntervalIntegrable γ volume p q
  sq : IntervalIntegrable (fun x => γ x ^ 2) volume p q
  ftc : ∀ x ∈ Icc p q, f x = f p + ∫ t in p..x, γ t

/-- The point of [p,q] nearest to x. -/
def clamp (p q x : ℝ) : ℝ := max p (min q x)

theorem clamp_mem (h : p ≤ q) (x : ℝ) : clamp p q x ∈ Icc p q :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clamp_eq (hx : x ∈ Icc p q) : clamp p q x = x := by
  rw [clamp, min_eq_right hx.2, max_eq_right hx.1]

theorem clamp_mono (p q : ℝ) : Monotone (clamp p q) := fun x y h => by unfold clamp; gcongr

theorem clamp_low (q : ℝ) (hx : x ≤ p) : clamp p q x = p := by
  rw [clamp, max_eq_left ((min_le_right _ _).trans hx)]

theorem clamp_high (hx : q ≤ x) (h : p ≤ q) : clamp p q x = q := by
  rw [clamp, min_eq_left hx, max_eq_right h]

/-- f on [p,q], constant outside. -/
def flat (f : ℝ → ℝ) (p q x : ℝ) : ℝ := f (clamp p q x)

/-- The left and the right end of the new density. -/
def lowEnd (f : ℝ → ℝ) (p : ℝ) : ℝ := p - lineCDF f p / f p
def highEnd (f : ℝ → ℝ) (q : ℝ) : ℝ := q + (1 - lineCDF f q) / f q
def span (f : ℝ → ℝ) (p q : ℝ) : ℝ := highEnd f q - lowEnd f p

/-- The map of the line that keeps [p,q]. -/
def push (f : ℝ → ℝ) (p q x : ℝ) : ℝ :=
  if x < p then p - (lineCDF f p - lineCDF f x) / f p
  else if x ≤ q then x else q + (lineCDF f x - lineCDF f q) / f q

namespace Core
variable (h : Core f γ p q)
include h

theorem ends : lowEnd f p ≤ p ∧ q ≤ highEnd f q := by
  have h1 := lineCDF_mem h.dens p
  have h2 := lineCDF_mem h.dens q
  constructor
  · have := div_nonneg h1.1 h.left.le
    unfold lowEnd; linarith
  · have := div_nonneg (sub_nonneg.mpr h2.2) h.right.le
    unfold highEnd; linarith

theorem span_pos : 0 < span f p q := by
  have := h.ends; have := h.lt; unfold span; linarith

theorem contOn : ContinuousOn f (Icc p q) := by
  have h1 : ContinuousOn (fun x => f p + ∫ t in p..x, γ t) (Icc p q) := by
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval' h.int left_mem_uIcc
    rwa [uIcc_of_le h.lt.le] at this
  exact h1.congr h.ftc

theorem flat_cont : Continuous (flat f p q) := by
  have hc : Continuous (clamp p q) := by unfold clamp; fun_prop
  exact h.contOn.comp_continuous hc fun x => clamp_mem h.lt.le x

theorem flat_nonneg (x : ℝ) : 0 ≤ flat f p q x := h.dens.nonneg _

/-- The slope of `flat`. -/
theorem flat_ftc (hy : y ≤ p) (x : ℝ) (hx : y ≤ x) :
    flat f p q x = f p + ∫ t in y..x, (Ioc p q).indicator γ t := by
  have h1 : ∫ t in y..x, (Ioc p q).indicator γ t = ∫ t in p..clamp p q x, γ t := by
    rw [intervalIntegral.integral_of_le hx, setIntegral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (clamp_mem h.lt.le x).1]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_Ioc, clamp, le_max_iff, le_min_iff]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨h3, .inr ⟨h4, h2⟩⟩
    · rintro ⟨h2, h3 | h3⟩
      · linarith
      · exact ⟨⟨hy.trans_lt h2, h3.2⟩, h2, h3.1⟩
  rw [h1]; exact h.ftc _ (clamp_mem h.lt.le x)

/-- The distribution function of the new density at `push x`. -/
theorem flat_mass (x : ℝ) : ∫ t in lowEnd f p..push f p q x, flat f p q t = lineCDF f x := by
  have hc := h.flat_cont
  have hi (a b) : IntervalIntegrable (flat f p q) volume a b := hc.intervalIntegrable _ _
  have hl (z : ℝ) (hz : z ≤ p) : ∫ t in lowEnd f p..z, flat f p q t = f p * (z - lowEnd f p) := by
    rw [intervalIntegral.integral_congr (g := fun _ => f p) fun t ht => ?_]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · simp only [flat]
      rw [clamp_low q]
      rcases mem_uIcc.mp ht with h1 | h1 <;> linarith [h.ends.1, h1.1, h1.2]
  have hp := h.left.ne'
  have hq := h.right.ne'
  have hlp : ∫ t in lowEnd f p..p, flat f p q t = lineCDF f p := by
    rw [hl p le_rfl, lowEnd]; field_simp; ring
  have hm (z : ℝ) (hz : z ∈ Icc p q) : ∫ t in lowEnd f p..z, flat f p q t = lineCDF f z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ p) (hi p _), hlp,
      ← eq_sub_iff_add_eq', lineCDF_sub h.dens]
    refine (intervalIntegral.integral_congr fun t ht => ?_).symm
    rw [uIcc_of_le hz.1] at ht
    simp only [flat]; rw [clamp_eq ⟨ht.1, ht.2.trans hz.2⟩]
  unfold push
  split_ifs with h1 h2
  · have := lineCDF_mono h.dens h1.le
    rw [hl _ (by have := div_nonneg (sub_nonneg.mpr this) h.left.le; linarith), lowEnd]
    field_simp; ring
  · exact hm x ⟨not_lt.mp h1, h2⟩
  · have h3 := lineCDF_mono h.dens (not_le.mp h2).le
    have h4 := div_nonneg (sub_nonneg.mpr h3) h.right.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ q) (hi q _),
      hm q ⟨h.lt.le, le_rfl⟩, intervalIntegral.integral_congr (g := fun _ => f q) fun t ht => ?_]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
    · simp only [flat]
      rw [uIcc_of_le (by linarith)] at ht
      rw [clamp_high ht.1 h.lt.le]

theorem flat_total : ∫ t in lowEnd f p..highEnd f q, flat f p q t = 1 := by
  have hi (a b) : IntervalIntegrable (flat f p q) volume a b := h.flat_cont.intervalIntegrable _ _
  have h1 := h.flat_mass q
  have hq := h.right.ne'
  simp only [push, h.lt.not_gt, le_refl, ite_true, ite_false] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ q) (hi q _), h1,
    intervalIntegral.integral_congr (g := fun _ => f q) fun t ht => ?_]
  · rw [intervalIntegral.integral_const, smul_eq_mul, highEnd]; field_simp; ring
  · simp only [flat]
    rw [uIcc_of_le h.ends.2] at ht
    rw [clamp_high ht.1 h.lt.le]

theorem push_mem (x : ℝ) : push f p q x ∈ Icc (lowEnd f p) (highEnd f q) := by
  have h1 := lineCDF_mem h.dens x
  have h2 := h.ends
  have h3 := h.lt
  unfold push
  split_ifs with h4 h5
  · have h6 := lineCDF_mono h.dens h4.le
    have h7 := div_nonneg (sub_nonneg.mpr h6) h.left.le
    have h8 := div_nonneg h1.1 h.left.le
    rw [sub_div] at h7 ⊢
    constructor
    · unfold lowEnd; linarith
    · linarith
  · constructor <;> linarith
  · have h6 := lineCDF_mono h.dens (not_le.mp h5).le
    have h7 := div_nonneg (sub_nonneg.mpr h6) h.right.le
    constructor
    · linarith
    · unfold highEnd; gcongr
      · exact h.right.le
      · exact h1.2

theorem push_measurable : Measurable (push f p q) := by
  have := (lineCDF_cont h.dens).measurable
  unfold push
  exact Measurable.ite measurableSet_Iio (by fun_prop)
    (Measurable.ite measurableSet_Iic measurable_id (by fun_prop))

omit h in
theorem push_eq (hx : x ∈ Icc p q) : push f p q x = x := by
  simp [push, hx.1.not_gt, hx.2]

/-- The order with respect to points of the window is kept. -/
theorem push_le (hx : x ∈ Ioo p q) (y : ℝ) : (push f p q y ≤ x ↔ y ≤ x) ∧ (push f p q y < x ↔ y < x) := by
  unfold push
  split_ifs with h1 h2
  · have h3 := div_nonneg (sub_nonneg.mpr (lineCDF_mono h.dens h1.le)) h.left.le
    exact ⟨⟨fun _ => by linarith [hx.1], fun _ => by linarith [hx.1]⟩,
      fun _ => by linarith [hx.1], fun _ => by linarith [hx.1]⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · have h3 := div_nonneg (sub_nonneg.mpr (lineCDF_mono h.dens (not_le.mp h2).le)) h.right.le
    have h4 := not_le.mp h2
    exact ⟨⟨fun _ => by linarith [hx.2], fun _ => by linarith [hx.2]⟩,
      fun _ => by linarith [hx.2], fun _ => by linarith [hx.2]⟩

end Core

/-! ### The density on [0,1] -/

/-- The new density, scaled to [0,1]. -/
def unitDens (f : ℝ → ℝ) (p q u : ℝ) : ℝ := span f p q * flat f p q (lowEnd f p + span f p q * u)

/-- The slope of `unitDens`. -/
def unitSlope (f γ : ℝ → ℝ) (p q u : ℝ) : ℝ :=
  span f p q ^ 2 * (Ioc p q).indicator γ (lowEnd f p + span f p q * u)

/-- The map from the line to [0,1]. -/
def unitMap (f : ℝ → ℝ) (p q x : ℝ) : ℝ := (push f p q x - lowEnd f p) / span f p q

namespace Core
variable (h : Core f γ p q)
include h

theorem slope_int (a b : ℝ) : IntervalIntegrable (unitSlope f γ p q) volume a b ∧
    IntervalIntegrable (fun u => unitSlope f γ p q u ^ 2) volume a b := by
  have e : (fun u => unitSlope f γ p q u ^ 2) = fun u => span f p q ^ 4 *
      (Ioc p q).indicator (fun x => γ x ^ 2) (lowEnd f p + span f p q * u) := by
    funext u
    unfold unitSlope
    by_cases h1 : lowEnd f p + span f p q * u ∈ Ioc p q
    · rw [indicator_of_mem h1, indicator_of_mem h1]; ring
    · rw [indicator_of_notMem h1, indicator_of_notMem h1]; ring
  have key {k : ℝ → ℝ} (hk : IntervalIntegrable k volume p q) :
      Integrable fun u => (Ioc p q).indicator k (lowEnd f p + span f p q * u) := by
    have h1 : Integrable ((Ioc p q).indicator k) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h.lt.le).mp hk)
    exact ((h1.comp_add_left (lowEnd f p)).comp_mul_left' h.span_pos.ne')
  rw [e]
  exact ⟨((key h.int).const_mul _).intervalIntegrable, ((key h.sq).const_mul _).intervalIntegrable⟩

theorem unit_ftc {u : ℝ} (hu : 0 ≤ u) :
    unitDens f p q u = unitDens f p q 0 + ∫ t in (0:ℝ)..u, unitSlope f γ p q t := by
  have hs := h.span_pos
  have h1 := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := u)
    (f := (Ioc p q).indicator γ) (span f p q) (lowEnd f p)
  rw [mul_zero, add_zero] at h1
  unfold unitDens unitSlope
  rw [intervalIntegral.integral_const_mul, pow_two, mul_assoc, h1, mul_zero, add_zero,
    h.flat_ftc h.ends.1 _ (by nlinarith), h.flat_ftc h.ends.1 _ le_rfl,
    intervalIntegral.integral_same]
  ring

omit h in
theorem unit_mass (u : ℝ) : ∫ t in (0:ℝ)..u, unitDens f p q t =
    ∫ x in lowEnd f p..lowEnd f p + span f p q * u, flat f p q x := by
  unfold unitDens
  rw [intervalIntegral.integral_const_mul]
  have h1 := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := u) (f := flat f p q)
    (span f p q) (lowEnd f p)
  rwa [mul_zero, add_zero] at h1

theorem unit_nonneg (u : ℝ) : 0 ≤ unitDens f p q u := mul_nonneg h.span_pos.le (h.flat_nonneg _)

theorem unit_total : ∫ t in (0:ℝ)..1, unitDens f p q t = 1 := by
  rw [unit_mass, mul_one, span, add_sub_cancel, h.flat_total]

/-- **The new density is in H¹[0,1].** -/
theorem unitDens_h1 : H1Density (unitDens f p q) := by
  obtain ⟨h1, h2⟩ := h1_iff.mpr ⟨unitSlope f γ p q, (h.slope_int 0 1).1, (h.slope_int 0 1).2,
    fun u hu => h.unit_ftc hu.1⟩
  exact ⟨h1, h2, fun u _ => h.unit_nonneg u, h.unit_total⟩

theorem unitMap_mem (x : ℝ) : unitMap f p q x ∈ Icc (0:ℝ) 1 := by
  have h1 := h.push_mem x
  have h2 := h.span_pos
  unfold unitMap
  refine ⟨div_nonneg (by linarith [h1.1]) h2.le, (div_le_one h2).mpr ?_⟩
  unfold span; linarith [h1.2]

theorem unitMap_measurable : Measurable (unitMap f p q) :=
  (h.push_measurable.sub_const _).div_const _

/-- **A sample from f becomes a sample from the new density.** -/
theorem unitMap_law : (tailLaw f).map (unitMap f p q) = densLaw (unitDens f p q) := by
  have hg := h.unitDens_h1
  rw [← hg.law_ext]
  refine law_of_prim h.dens hg.dens h.unitMap_measurable h.unitMap_mem fun x => ?_
  have h1 := h.unitMap_mem x
  have e1 : prim (ext (unitDens f p q)) (unitMap f p q x) = prim (unitDens f p q) (unitMap f p q x) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h1.1] at ht
    exact ext_eq ⟨ht.1, ht.2.trans h1.2⟩
  rw [e1, prim, unit_mass, ← h.flat_mass x]
  congr 1
  rw [unitMap, mul_div_cancel₀ _ h.span_pos.ne']; ring

end Core
end OracleCount.StringLine
