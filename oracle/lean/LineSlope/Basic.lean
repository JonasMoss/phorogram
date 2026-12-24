module

public import LineRisk.Risk

/-! # The criterion with a slope, on the line

`lineGap X B x` is the empirical distribution function minus the integral of the histogram up to x.
`lineCrit` is ∫ H² - 2 ∫ lineGap · s. `lineLoss_slope`: with s = f' it is the loss up to a term that
does not depend on the histogram. There are no boundary terms. `crit_sub`: the price of a wrong
slope. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk
variable {f s : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {w τ x l r : ℝ} {e : ℝ × ℝ}

/-- The empirical distribution function minus the integral of the histogram. -/
def lineGap (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  leftCDF X x - ∫ t in Iic x, histogram X B t

/-- **The criterion** with the slope s. -/
def lineCrit (X : Fin n → ℝ) (s : ℝ → ℝ) (B : Bins) : ℝ :=
  (∫ x, histogram X B x ^ 2) - 2 * ∫ x, lineGap X B x * s x

/-- Fits with bins of length at most w. Stretches without observations need no bin. -/
def LineShort (X : Fin n → ℝ) (w : ℝ) (B : Bins) : Prop := LineFit X B ∧ ∀ e ∈ B, e.2 - e.1 ≤ w

/-- B minimizes the criterion up to τ over the fits with bins of length at most w. -/
def LineSlopeFit (X : Fin n → ℝ) (w : ℝ) (s : ℝ → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  LineShort X w B ∧ ∀ C, LineShort X w C → lineCrit X s B ≤ lineCrit X s C + τ

/-! ### The gap, bin by bin -/

/-- The gap on one bin. -/
def binGap (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ → ℝ :=
  (Ico e.1 e.2).indicator fun x => sampleMass X e.1 x - sampleHeight X e.1 e.2 * (x - e.1)

theorem leftCDF_fit (hB : LineFit X B) (x : ℝ) :
    leftCDF X x = ∑ e ∈ B, sampleMass X (min x e.1) (min x e.2) := by
  simp only [leftCDF, sampleMass]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : X i < x
  · obtain ⟨e, he, hie⟩ := hB.covers i
    rw [Finset.sum_eq_single e]
    · rw [ite_eq_left hi, ite_eq_left ⟨(min_le_right _ _).trans hie.1, lt_min hi hie.2⟩]
    · intro e' he' hne
      refine ite_eq_right fun h => ?_
      refine disjoint_left.mp (hB.disjoint he' he hne) ⟨?_, h.2.trans_le (min_le_right _ _)⟩ hie
      rcases min_le_iff.mp h.1 with h' | h'
      · exact (hi.not_ge h').elim
      · exact h'
    · exact fun h => (h he).elim
  · rw [ite_eq_right hi, Finset.sum_eq_zero fun e _ => ?_]
    exact ite_eq_right fun h => hi (h.2.trans_le (min_le_left _ _))

theorem histogram_prim (X : Fin n → ℝ) (B : Bins) (x : ℝ) :
    ∫ t in Iic x, histogram X B t =
      ∑ e ∈ B, sampleHeight X e.1 e.2 * max (min x e.2 - e.1) 0 := by
  unfold histogram
  have hi (e : ℝ × ℝ) : IntegrableOn
      ((Ico e.1 e.2).indicator fun _ => sampleHeight X e.1 e.2) (Iio x) :=
    ((integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp))).integrableOn
  rw [integral_Iic_eq_integral_Iio, integral_finsetSum _ fun e _ => hi e]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : Iio x ∩ Ico e.1 e.2 = Ico e.1 (min x e.2) := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Ico, lt_min_iff]; tauto
  rw [setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_comm, h,
    Real.volume_real_Ico]

/-- The gap vanishes at the ends of the bins and outside. -/
theorem lineGap_eq (hB : LineFit X B) (x : ℝ) : lineGap X B x = ∑ e ∈ B, binGap X e x := by
  rw [lineGap, leftCDF_fit hB, histogram_prim, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 := hB.proper e he
  rcases lt_or_ge x e.1 with h | h
  · rw [binGap, indicator_of_notMem (show x ∉ Ico e.1 e.2 from fun hx => h.not_ge hx.1), min_eq_left h.le,
      min_eq_left (h.trans h1).le, max_eq_right (by linarith), sampleMass_eq X le_rfl]
    ring
  rw [min_eq_right h]
  rcases lt_or_ge x e.2 with h2 | h2
  · rw [binGap, indicator_of_mem (show x ∈ Ico e.1 e.2 from ⟨h, h2⟩), min_eq_left h2.le, max_eq_left (by linarith)]
  · rw [binGap, indicator_of_notMem (show x ∉ Ico e.1 e.2 from fun hx => hx.2.not_ge h2), min_eq_right h2,
      max_eq_left (by linarith), sampleHeight, div_mul_cancel₀ _ (sub_pos.mpr h1).ne', sub_self]

theorem sampleMass_measurable (X : Fin n → ℝ) (l : ℝ) : Measurable fun x => sampleMass X l x := by
  unfold sampleMass
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite ((MeasurableSet.const (l ≤ X i)).inter measurableSet_Ioi)
    measurable_const measurable_const

theorem binGap_memLp (X : Fin n → ℝ) (e : ℝ × ℝ) : MemLp (binGap X e) 2 volume := by
  refine (memLp_indicator_iff_restrict (s := Ico e.1 e.2)
    measurableSet_Ico.nullMeasurableSet).mpr ?_
  have hm : Measurable fun x => sampleMass X e.1 x - sampleHeight X e.1 e.2 * (x - e.1) :=
    (sampleMass_measurable X e.1).sub (by fun_prop)
  refine MemLp.of_bound hm.aestronglyMeasurable (1 + |sampleHeight X e.1 e.2| * (e.2 - e.1))
    ((ae_restrict_iff' measurableSet_Ico).mpr (ae_of_all _ fun x hx => ?_))
  have h1 : 0 ≤ sampleMass X e.1 x := by rw [sampleMass_card]; positivity
  have h2 := sampleMass_le_one X e.1 x
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add (abs_le.mpr ⟨by linarith, h2⟩) ?_)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (abs_nonneg _)

theorem lineGap_memLp (hB : LineFit X B) : MemLp (lineGap X B) 2 volume := by
  rw [show lineGap X B = fun x => ∑ e ∈ B, binGap X e x from funext (lineGap_eq hB)]
  exact memLp_finsetSum _ fun e _ => binGap_memLp X e

theorem deriv_memLp (h : LineH1 f) : MemLp (deriv f) 2 volume :=
  (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).mpr h.deriv_sq

/-! ### By parts -/

private theorem jump_part (h : LineH1 f) (hlr : l < r) (y : ℝ) :
    IntervalIntegrable (fun x => (if l ≤ y ∧ y < x then (1:ℝ) else 0) * deriv f x) volume l r ∧
    ∫ x in l..r, (if l ≤ y ∧ y < x then (1:ℝ) else 0) * deriv f x =
      if y ∈ Ico l r then f r - f y else 0 := by
  have hz (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hg : ∀ x ∈ Ioc a b, g x = 0) :
      IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x = 0 := by
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (integrableOn_congr_fun hg measurableSet_Ioc).mpr integrableOn_zero
    · rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc hg]
      simp
  by_cases hy : y ∈ Ico l r
  · obtain ⟨a1, a2⟩ := hz (fun x => (if l ≤ y ∧ y < x then (1:ℝ) else 0) * deriv f x) l y hy.1
      fun x hx => by rw [ite_eq_right fun h => h.2.not_ge hx.2, zero_mul]
    have hc : ∀ x ∈ Ioc y r, (if l ≤ y ∧ y < x then (1:ℝ) else 0) * deriv f x = deriv f x :=
      fun x hx => by rw [ite_eq_left ⟨hy.1, hx.1⟩, one_mul]
    have b1 : IntervalIntegrable (fun x => (if l ≤ y ∧ y < x then (1:ℝ) else 0) * deriv f x)
        volume y r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.2.le]
      exact (integrableOn_congr_fun hc measurableSet_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.2.le).mp (lineH1_int h y r))
    refine ⟨a1.trans b1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals a1 b1, a2, zero_add, ite_eq_left hy,
      lineH1_ftc h, intervalIntegral.integral_of_le hy.2.le,
      setIntegral_congr_fun measurableSet_Ioc hc, intervalIntegral.integral_of_le hy.2.le]
  · rw [ite_eq_right hy]
    refine hz _ l r hlr.le fun x hx => ?_
    rw [ite_eq_right fun h => hy ⟨h.1, h.2.trans_le hx.2⟩, zero_mul]

private theorem line_part (h : LineH1 f) (l r : ℝ) :
    ∫ x in l..r, (x - l) * deriv f x = (r - l) * f r - ∫ x in l..r, f x := by
  have h1 : AbsolutelyContinuousOnInterval (fun x : ℝ => x - l) l r :=
    (contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have h2 := h1.integral_mul_deriv_eq_deriv_mul (h.ac l r)
  have h3 : ∀ x, deriv (fun x : ℝ => x - l) x = 1 := fun x => by simp
  simp only [h3, one_mul, sub_self, zero_mul, sub_zero] at h2
  exact h2

/-- By parts on one bin. -/
theorem binGap_parts (h : LineH1 f) (X : Fin n → ℝ) (he : e.1 < e.2) :
    ∫ x, binGap X e x * deriv f x = sampleHeight X e.1 e.2 * (∫ x in Ico e.1 e.2, f x) -
      (∑ i, if X i ∈ Ico e.1 e.2 then f (X i) else 0) / n := by
  obtain ⟨l, r⟩ := e
  dsimp only at he ⊢
  have e0 : (fun x => binGap X (l,r) x * deriv f x) = (Ico l r).indicator fun x =>
      (sampleMass X l x - sampleHeight X l r * (x - l)) * deriv f x := by
    funext x; simp only [binGap, indicator]; split <;> simp
  rw [e0, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le he.le,
    ← intervalIntegral.integral_of_le he.le]
  have e1 : (fun x => (sampleMass X l x - sampleHeight X l r * (x - l)) * deriv f x) = fun x =>
      (∑ i, (if l ≤ X i ∧ X i < x then (1:ℝ) else 0) * deriv f x) / n -
        sampleHeight X l r * ((x - l) * deriv f x) := by
    funext x; rw [← Finset.sum_mul, sampleMass]; ring
  have i1 : IntervalIntegrable (fun x => (∑ i, (if l ≤ X i ∧ X i < x then (1:ℝ) else 0) *
      deriv f x) / n) volume l r := by
    have := (IntervalIntegrable.sum Finset.univ fun i _ => (jump_part h he (X i)).1).div_const (n:ℝ)
    simpa only [Finset.sum_apply] using this
  have i2 : IntervalIntegrable (fun x => (x - l) * deriv f x) volume l r :=
    (lineH1_int h l r).continuousOn_mul (by fun_prop)
  rw [e1, intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum fun i _ => (jump_part h he (X i)).1,
    intervalIntegral.integral_const_mul, line_part h]
  simp_rw [fun i => (jump_part h he (X i)).2]
  have e2 : (∑ i, if X i ∈ Ico l r then f r - f (X i) else 0) / (n:ℝ) =
      sampleMass X l r * f r - (∑ i, if X i ∈ Ico l r then f (X i) else 0) / n := by
    rw [sampleMass, div_mul_eq_mul_div, ← sub_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : l ≤ X i ∧ X i < r
    · rw [ite_eq_left (show X i ∈ Ico l r from hi), ite_eq_left hi,
        ite_eq_left (show X i ∈ Ico l r from hi), one_mul]
    · rw [ite_eq_right (show X i ∉ Ico l r from hi), ite_eq_right hi,
        ite_eq_right (show X i ∉ Ico l r from hi)]; ring
  have hw := (sub_pos.mpr he).ne'
  rw [e2, sampleHeight]
  field_simp
  ring

/-- The part of the loss that does not depend on the histogram. -/
def lineConst (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := (∫ x, f x ^ 2) - 2 * ((∑ i, f (X i)) / n)

/-- By parts on the line. -/
theorem gap_parts (h : LineH1 f) (hB : LineFit X B) : ∫ x, lineGap X B x * deriv f x =
    (∑ e ∈ B, sampleHeight X e.1 e.2 * ∫ x in Ico e.1 e.2, f x) - (∑ i, f (X i)) / n := by
  have hi (e : ℝ × ℝ) : Integrable fun x => binGap X e x * deriv f x :=
    (binGap_memLp X e).integrable_mul (deriv_memLp h)
  simp_rw [lineGap_eq hB, Finset.sum_mul]
  rw [integral_finsetSum _ fun e _ => hi e,
    Finset.sum_congr rfl fun e he => binGap_parts h X (hB.proper e he), Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e, he, hi⟩ := hB.covers i
  rw [Finset.sum_eq_single_of_mem e he, ite_eq_left hi]
  exact fun g hg hne => ite_eq_right fun hx => disjoint_left.mp (hB.disjoint hg he hne) hx hi

/-- **The identity on the line.** Up to a constant the loss is the criterion with the slope f'. -/
theorem lineLoss_slope (h : LineH1 f) (hB : LineFit X B) :
    lineLoss f X B = lineCrit X (deriv f) B + lineConst f X := by
  have h1 := hB.loss_eq (f := fun _ => 0) (by simp) (by simp)
  simp only [lineLoss, sub_zero, binValue, integral_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at h1
  rw [lineCrit, h1, gap_parts h hB, hB.loss_eq h.density.integrable h.density.sq, lineConst]
  have h2 : ∑ e ∈ B, binValue f X e.1 e.2 = (∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) -
      2 * ∑ e ∈ B, sampleHeight X e.1 e.2 * ∫ x in Ico e.1 e.2, f x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [binValue, sampleHeight]; ring
  rw [h2]; ring

theorem cauchy_line {g k : ℝ → ℝ} (hg : MemLp g 2 volume) (hk : MemLp k 2 volume) :
    |∫ x, g x * k x| ≤ √(∫ x, g x ^ 2) * √(∫ x, k x ^ 2) := by
  have h1 : ∫ x, g x * k x = inner ℝ (hk.toLp k) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp
  rw [h1, ← norm_toLp_eq hg, ← norm_toLp_eq hk, mul_comm]
  exact abs_real_inner_le_norm _ _

/-- The price of a wrong slope. -/
theorem crit_sub (h : LineH1 f) (hs : MemLp s 2 volume) (hB : LineFit X B) :
    |lineCrit X s B - lineCrit X (deriv f) B| ≤
      2 * (√(∫ x, lineGap X B x ^ 2) * √(∫ x, (s x - deriv f x) ^ 2)) := by
  have hg := lineGap_memLp hB
  have hd := deriv_memLp h
  have e : lineCrit X s B - lineCrit X (deriv f) B =
      -2 * ∫ x, lineGap X B x * (s x - deriv f x) := by
    have i1 : Integrable fun x => lineGap X B x * s x := hg.integrable_mul hs
    have i2 : Integrable fun x => lineGap X B x * deriv f x := hg.integrable_mul hd
    simp_rw [mul_sub]
    rw [integral_sub i1 i2, lineCrit, lineCrit]; ring
  rw [e, abs_mul, abs_neg, abs_two]
  exact mul_le_mul_of_nonneg_left (cauchy_line hg (hs.sub hd)) zero_le_two

end OracleCount.LineSlope
