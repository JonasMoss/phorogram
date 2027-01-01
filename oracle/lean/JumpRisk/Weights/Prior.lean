module

public import JumpRisk.Interface

/-! # A prior on dyadic trees of constants and lines

A model of depth d on the interval (a,a+w] has one mark and two models of depth d-1. The mark is a
kind (split, constant, line) and a number t in [-1,1]. `dens` is its density relative to the uniform
law on the interval:

* a constant is 1 and a line is 1+tu, where u runs from -1 to 1 on the interval,
* a split gives the left half the share (1+t)/2 of the mass, and each half has its own model.

`prior N d w` draws all marks independently: split with probability 1/2, constant or line with
probability 1/4 each. The number t has the law `tLaw τ` with τ = (Nw+1)^{-1/2}, which is symmetric
with P(|t| ≤ x) = (1 - 1/(1+log(1+x/τ)))/Z on [0,1], see `raw_Icc`. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights

/-- What happens at a node. -/
inductive Kind
  | split | const | line
  deriving DecidableEq

instance : MeasurableSpace Kind := ⊤
instance : DiscreteMeasurableSpace Kind := ⟨fun _ => trivial⟩

/-- Split with probability 1/2, constant or line with probability 1/4 each. -/
def kindLaw : Measure Kind :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac .split + (4⁻¹ : ℝ≥0∞) • Measure.dirac .const +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac .line

/-- The density of t before normalization. -/
def bump (τ t : ℝ) : ℝ := 1 / ((τ + |t|) * (1 + Real.log (1 + |t| / τ)) ^ 2)

/-- The law of t before normalization. -/
def raw (τ : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1) 1)).withDensity fun t => ENNReal.ofReal (bump τ t)

/-- **The law of t.** -/
def tLaw (τ : ℝ) : Measure ℝ := (raw τ univ)⁻¹ • raw τ

/-- The noise level of a node of width w. -/
def noise (N w : ℝ) : ℝ := 1 / √(N * w + 1)

/-- The models of depth d. -/
def Conf : ℕ → Type
  | 0 => Unit
  | d+1 => (Kind × ℝ) × Conf d × Conf d

instance confSpace : ∀ d, MeasurableSpace (Conf d)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | d+1 => @Prod.instMeasurableSpace _ _ _ (@Prod.instMeasurableSpace _ _ (confSpace d) (confSpace d))

/-- **The prior** on the models of depth d on an interval of width w. -/
def prior (N : ℝ) : (d : ℕ) → ℝ → Measure (Conf d)
  | 0, _ => (Measure.dirac () : Measure Unit)
  | d+1, w => (kindLaw.prod (tLaw (noise N w))).prod ((prior N d (w/2)).prod (prior N d (w/2)))

/-- **The density of a model** relative to the uniform law on (a,a+w]. -/
def dens : (d : ℕ) → Conf d → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 1
  | d+1, ((k, t), l, r), a, w, x => match k with
    | .const => 1
    | .line => 1 + t * (2 * (x - a) / w - 1)
    | .split => if x ≤ a + w/2 then (1 + t) * dens d l a (w/2) x
        else (1 - t) * dens d r (a + w/2) (w/2) x

variable {τ N w a x : ℝ} {d : ℕ}

instance kind_prob : IsProbabilityMeasure kindLaw where
  measure_univ := by
    simp only [kindLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [add_assoc, ← two_mul, show (4:ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, ENNReal.inv_two_add_inv_two]

theorem bump_pos (hτ : 0 < τ) (t : ℝ) : 0 < bump τ t := by
  have : 0 ≤ Real.log (1 + |t| / τ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  unfold bump; positivity

theorem bump_cont (hτ : 0 < τ) : Continuous (bump τ) := by
  have h (t : ℝ) : 0 < 1 + |t| / τ := by positivity
  have h2 (t : ℝ) : 0 ≤ Real.log (1 + |t| / τ) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  unfold bump
  refine continuous_const.div ((continuous_const.add continuous_abs).mul ((continuous_const.add
    (Continuous.log (by fun_prop) fun t => (h t).ne')).pow 2)) fun t => ?_
  have := h2 t; positivity

/-- The integral of the density of t. -/
theorem bump_int (hτ : 0 < τ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0:ℝ)..x, bump τ t = 1 - 1 / (1 + Real.log (1 + x / τ)) := by
  have h2 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.log (1 + t / τ) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => -(1 / (1 + Real.log (1 + t / τ)))) hx ?_ (fun t ht => ?_)
    ((bump_cont hτ).intervalIntegrable _ _)]
  · simp; ring
  · refine (ContinuousOn.div continuousOn_const (continuousOn_const.add
      (ContinuousOn.log (by fun_prop) fun t ht => ?_)) fun t ht => ?_).neg
    · have : 0 ≤ t / τ := div_nonneg ht.1 hτ.le
      linarith
    · have h3 : 0 < 1 + Real.log (1 + t / τ) := by linarith [h2 ht.1]
      exact h3.ne'
  · have ht0 := ht.1
    have h3 : 0 < 1 + t / τ := by positivity
    have h4 := h2 ht0.le
    have h1 := ((((hasDerivAt_id' t).div_const τ).const_add 1).log h3.ne').const_add 1
    have h5 := (h1.inv (by positivity)).neg
    convert h5 using 1
    · ext y; simp
    · rw [bump, abs_of_pos ht0]; field_simp

/-- **The law of t**: symmetric, with the stated distribution function up to a constant. -/
theorem raw_Icc (hτ : 0 < τ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    raw τ (Icc (-x) x) = ENNReal.ofReal (2 * (1 - 1 / (1 + Real.log (1 + x / τ)))) := by
  rw [raw, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 (Icc_subset_Icc (neg_le_neg h1) h1),
    ← ofReal_integral_eq_lintegral_ofReal ((bump_cont hτ).integrableOn_Icc)
      (ae_of_all _ fun t => (bump_pos hτ t).le), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    ((bump_cont hτ).intervalIntegrable _ _) ((bump_cont hτ).intervalIntegrable _ _), bump_int hτ hx]
  have h2 : ∫ t in (-x)..0, bump τ t = ∫ t in (0:ℝ)..x, bump τ t := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := x) (bump τ)
    rw [neg_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun t _ => by simp [bump]
  rw [h2, bump_int hτ hx]; ring

theorem raw_univ (hτ : 0 < τ) :
    raw τ univ = ENNReal.ofReal (2 * (1 - 1 / (1 + Real.log (1 + 1 / τ)))) := by
  rw [← raw_Icc hτ zero_le_one le_rfl, raw, withDensity_apply _ measurableSet_Icc,
    withDensity_apply _ .univ, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Icc,
    inter_self]

theorem raw_bounds (hτ : 0 < τ) : raw τ univ ≠ 0 ∧ raw τ univ ≤ 2 := by
  have h : 0 < Real.log (1 + 1 / τ) := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have h1 : 1 / (1 + Real.log (1 + 1 / τ)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h2 : 0 < 1 / (1 + Real.log (1 + 1 / τ)) := by positivity
  rw [raw_univ hτ]
  refine ⟨(ENNReal.ofReal_pos.2 (by linarith)).ne', ?_⟩
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem tLaw_prob (hτ : 0 < τ) : IsProbabilityMeasure (tLaw τ) where
  measure_univ := by
    rw [tLaw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (raw_bounds hτ).1
      ((raw_bounds hτ).2.trans_lt ENNReal.ofNat_lt_top).ne]

theorem tLaw_ae : ∀ᵐ t ∂tLaw τ, |t| < 1 := by
  refine Measure.ae_smul_measure (withDensity_absolutelyContinuous _ _ ?_) _
  have h1 : ∀ᵐ t : ℝ, t ≠ -1 := by simp [ae_iff]
  have h2 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h1, ae_restrict_of_ae h2]
    with t h3 h4 h5
  exact abs_lt.2 ⟨lt_of_le_of_ne h3.1 h4.symm, lt_of_le_of_ne h3.2 h5⟩

theorem noise_pos (hN : 0 ≤ N) (hw : 0 ≤ w) : 0 < noise N w := by unfold noise; positivity

theorem prior_prob (hN : 0 ≤ N) : ∀ (d : ℕ) {w : ℝ}, 0 ≤ w → IsProbabilityMeasure (prior N d w)
  | 0, _, _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | d+1, w, hw => by
      have h1 := prior_prob hN d (div_nonneg hw two_pos.le)
      have h2 := tLaw_prob (noise_pos hN hw)
      exact inferInstanceAs (IsProbabilityMeasure
        ((kindLaw.prod (tLaw (noise N w))).prod ((prior N d (w/2)).prod (prior N d (w/2)))))

/-- All numbers t are strictly between -1 and 1. -/
def Valid : (d : ℕ) → Conf d → Prop
  | 0, _ => True
  | d+1, ((_, t), l, r) => |t| < 1 ∧ Valid d l ∧ Valid d r

theorem prior_valid (hN : 0 ≤ N) : ∀ (d : ℕ) {w : ℝ}, 0 ≤ w → ∀ᵐ c ∂prior N d w, Valid d c
  | 0, _, _ => ae_of_all _ fun _ => trivial
  | d+1, w, hw => by
      have hw' := div_nonneg hw two_pos.le
      have h1 := prior_prob hN d hw'
      have h2 := tLaw_prob (noise_pos hN hw)
      have h3 := prior_valid hN d hw'
      have a1 : ∀ᵐ m ∂kindLaw.prod (tLaw (noise N w)), |m.2| < 1 :=
        Measure.quasiMeasurePreserving_snd.ae tLaw_ae
      have a2 : ∀ᵐ p ∂(prior N d (w/2)).prod (prior N d (w/2)), Valid d p.1 ∧ Valid d p.2 :=
        (Measure.quasiMeasurePreserving_fst.ae h3).and (Measure.quasiMeasurePreserving_snd.ae h3)
      exact (Measure.quasiMeasurePreserving_fst.ae a1).and
        (Measure.quasiMeasurePreserving_snd.ae a2)

theorem dens_meas : ∀ (d : ℕ) (a w : ℝ), Measurable fun p : Conf d × ℝ => dens d p.1 a w p.2
  | 0, _, _ => measurable_const
  | d+1, a, w => by
      have hl := (dens_meas d a (w/2)).comp (f := fun p : ((Kind × ℝ) × Conf d × Conf d) × ℝ =>
        (p.1.2.1, p.2)) (by fun_prop)
      have hr := (dens_meas d (a + w/2) (w/2)).comp
        (f := fun p : ((Kind × ℝ) × Conf d × Conf d) × ℝ => (p.1.2.2, p.2)) (by fun_prop)
      have hk (k : Kind) : MeasurableSet {p : ((Kind × ℝ) × Conf d × Conf d) × ℝ | p.1.1.1 = k} :=
        (measurable_fst.comp (measurable_fst.comp measurable_fst)) (measurableSet_singleton k)
      have h : Measurable fun p : ((Kind × ℝ) × Conf d × Conf d) × ℝ =>
          if p.1.1.1 = .const then (1:ℝ) else if p.1.1.1 = .line then
            1 + p.1.1.2 * (2 * (p.2 - a) / w - 1) else
            if p.2 ≤ a + w/2 then (1 + p.1.1.2) * dens d p.1.2.1 a (w/2) p.2
              else (1 - p.1.1.2) * dens d p.1.2.2 (a + w/2) (w/2) p.2 := by
        refine Measurable.ite (hk _) measurable_const (Measurable.ite (hk _) (by fun_prop)
          (Measurable.ite (measurableSet_le measurable_snd measurable_const)
            (Measurable.mul (by fun_prop) hl) (Measurable.mul (by fun_prop) hr)))
      refine (congrArg Measurable (funext ?_)).mp h
      rintro ⟨⟨⟨k, t⟩, l, r⟩, x⟩
      cases k <;> simp [dens]

theorem line_bounds {t : ℝ} (hw : 0 < w) (hx : x ∈ Ioc a (a+w)) :
    1 - |t| ≤ 1 + t * (2 * (x - a) / w - 1) ∧ 1 + t * (2 * (x - a) / w - 1) ≤ 1 + |t| := by
  have h1 : |2 * (x - a) / w - 1| ≤ 1 := by
    rw [abs_le]; constructor
    · have : 0 ≤ 2 * (x - a) / w := div_nonneg (by linarith [hx.1]) hw.le
      linarith
    · have : 2 * (x - a) / w ≤ 2 := (div_le_iff₀ hw).2 (by linarith [hx.2])
      linarith
  have h2 : |t * (2 * (x - a) / w - 1)| ≤ |t| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
  constructor <;> linarith [abs_le.1 h2]

/-- A valid density is bounded, and bounded away from zero. -/
theorem dens_bounds : ∀ (d : ℕ) (c : Conf d) (a : ℝ) {w : ℝ}, 0 < w → Valid d c →
    ∃ l > 0, ∀ x ∈ Ioc a (a+w), l ≤ dens d c a w x ∧ dens d c a w x ≤ 2 ^ d
  | 0, _, _, _, _, _ => ⟨1, one_pos, fun _ _ => by simp [dens]⟩
  | d+1, ((k, t), l, r), a, w, hw, ⟨ht, hl, hr⟩ => by
      obtain ⟨m1, p1, b1⟩ := dens_bounds d l a (half_pos hw) hl
      obtain ⟨m2, p2, b2⟩ := dens_bounds d r (a + w/2) (half_pos hw) hr
      have h2 : (1:ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
      have ht' : 0 < 1 - |t| := by linarith
      have ha := abs_nonneg t
      have := neg_abs_le t
      have := le_abs_self t
      refine ⟨(1 - |t|) * min 1 (min m1 m2), by positivity, fun x hx => ?_⟩
      have hm1 : min 1 (min m1 m2) ≤ 1 := min_le_left _ _
      have hm2 : min 1 (min m1 m2) ≤ m1 := (min_le_right _ _).trans (min_le_left _ _)
      have hm3 : min 1 (min m1 m2) ≤ m2 := (min_le_right _ _).trans (min_le_right _ _)
      have hm0 : 0 < min 1 (min m1 m2) := by positivity
      rw [pow_succ']
      cases k with
      | const => simp only [dens]; constructor <;> nlinarith
      | line =>
        have := line_bounds (t := t) hw hx
        simp only [dens]; constructor <;> nlinarith
      | split =>
        simp only [dens]
        split_ifs with h
        · obtain ⟨q1, q2⟩ := b1 x ⟨hx.1, h⟩
          exact ⟨mul_le_mul (by linarith) (hm2.trans q1) hm0.le (by linarith),
            mul_le_mul (by linarith) q2 (p1.le.trans q1) two_pos.le⟩
        · obtain ⟨q1, q2⟩ := b2 x ⟨not_le.1 h, by linarith [hx.2]⟩
          exact ⟨mul_le_mul (by linarith) (hm3.trans q1) hm0.le (by linarith),
            mul_le_mul (by linarith) q2 (p2.le.trans q1) two_pos.le⟩

theorem dens_ii (c : Conf d) (hw : 0 < w) (hc : Valid d c) :
    IntervalIntegrable (dens d c a w) volume a (a+w) := by
  obtain ⟨l, p, b⟩ := dens_bounds d c a hw hc
  have hm : Measurable (dens d c a w) := (dens_meas d a w).comp (measurable_const.prodMk measurable_id)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine Measure.integrableOn_of_bounded (M := 2 ^ d) (by simp) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (p.le.trans (b x hx).1)]
  exact (b x hx).2

/-- Every model has mass one. -/
theorem dens_int : ∀ (d : ℕ) (c : Conf d) (a : ℝ) {w : ℝ}, 0 < w → Valid d c →
    ∫ x in a..(a+w), dens d c a w x = w
  | 0, _, _, _, _, _ => by simp [dens]
  | d+1, ((k, t), l, r), a, w, hw, ⟨ht, hl, hr⟩ => by
      cases k with
      | const => simp [dens]
      | line =>
        have e : ∀ x, 1 + t * (2 * (x - a) / w - 1) = (1 - t - t * 2 * a / w) + (t * 2 / w) * x :=
          fun x => by ring
        simp only [dens, e]
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_id.const_mul _), intervalIntegral.integral_const_mul,
          integral_id, intervalIntegral.integral_const, smul_eq_mul]
        field_simp; ring
      | split =>
        have hw' := half_pos hw
        have i1 := dens_ii (a := a) l hw' hl
        have i2 := dens_ii (a := a + w/2) r hw' hr
        have e0 : a + w/2 + w/2 = a + w := by ring
        rw [e0] at i2
        have h2 := dens_int d r (a + w/2) hw' hr
        rw [e0] at h2
        have c1 : ∀ x ∈ uIoc a (a + w/2), (1 + t) * dens d l a (w/2) x =
            dens (d+1) ((.split, t), l, r) a w x := fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; simp [dens, hx.2]
        have c2 : ∀ x ∈ uIoc (a + w/2) (a + w), (1 - t) * dens d r (a + w/2) (w/2) x =
            dens (d+1) ((.split, t), l, r) a w x := fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx; simp [dens, not_le.2 hx.1]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((i1.const_mul (1+t)).congr c1) ((i2.const_mul (1-t)).congr c2),
          ← intervalIntegral.integral_congr_ae (ae_of_all _ c1),
          ← intervalIntegral.integral_congr_ae (ae_of_all _ c2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          dens_int d l a hw' hl, h2]
        ring

end OracleCount.JumpRisk.Weights
