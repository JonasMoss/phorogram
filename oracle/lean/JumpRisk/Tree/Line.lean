module

public import JumpRisk.Tree.Moment

/-! # The least squares line on one piece

`lineFit Y a w` is the least squares line of the sample Y on (a, a+w]. Its mean squared error is
at most the error of any line plus 2M/m, where f ≤ M and m is the size of the sample. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk

/-- A law P on the line which has a density f with values in [0,M] on (0,1]. The function f is zero
outside of (0,1], but P may have mass there. -/
structure Box (M : ℝ) (P : Measure ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ M
  out : ∀ x, x ∉ Ioc (0:ℝ) 1 → f x = 0
  prob : IsProbabilityMeasure P
  law : P.restrict (Ioc 0 1) = volume.withDensity fun x => ENNReal.ofReal (f x)

variable {M : ℝ} {P : Measure ℝ} {f : ℝ → ℝ} {a w : ℝ}

theorem Box.nonneg' (h : Box M P f) : 0 ≤ M := (h.nonneg 0).trans (h.le 0)

/-- Means of functions on (0,1] are integrals against the density. -/
theorem Box.law_integral (h : Box M P f) {φ : ℝ → ℝ} (hφ : ∀ x, x ∉ Ioc (0:ℝ) 1 → φ x = 0) :
    ∫ x, φ x ∂P = ∫ x, f x * φ x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hφ, h.law,
    integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem Box.law_indicator (h : Box M P f) (ha : 0 ≤ a) (hw : 0 ≤ w) (h1 : a + w ≤ 1)
    (φ : ℝ → ℝ) : ∫ x, (Ioc a (a+w)).indicator φ x ∂P = ∫ x in a..(a+w), f x * φ x := by
  rw [h.law_integral fun x hx => indicator_of_notMem
      (fun hy => hx (Ioc_subset_Ioc ha h1 hy)) _, intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ Ioc a (a+w) <;> simp [hx])

theorem Box.intervalIntegrable (h : Box M P f) {φ : ℝ → ℝ} (hφ : Continuous φ) (a b : ℝ) :
    IntervalIntegrable (fun x => f x * φ x) volume a b := by
  have h0 : IntervalIntegrable f volume a b := by
    refine (intervalIntegrable_const (c := M)).mono_fun h.meas.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simpa [abs_of_nonneg, h.nonneg, h.nonneg'] using h.le x
  exact h0.mul_continuousOn hφ.continuousOn

theorem Box.sq_integrable (h : Box M P f) (a b : ℝ) :
    IntervalIntegrable (fun x => f x ^ 2) volume a b := by
  refine (intervalIntegrable_const (c := M ^ 2)).mono_fun (h.meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simpa using pow_le_pow_left₀ (h.nonneg x) (h.le x) 2

/-- The indicator of the piece. -/
def u0 (a w : ℝ) : ℝ → ℝ := (Ioc a (a+w)).indicator fun _ => 1

/-- The centred coordinate on the piece. -/
def u1 (a w : ℝ) : ℝ → ℝ := (Ioc a (a+w)).indicator fun x => x - (a + w/2)

variable {ι : Type*} [Fintype ι]

/-- **The least squares line** of a sample on the piece (a, a+w]. -/
def lineFit (Y : ι → ℝ) (a w x : ℝ) : ℝ :=
  emp Y (u0 a w) / w + 12 / w ^ 3 * emp Y (u1 a w) * (x - (a + w/2))

theorem u0_meas : Measurable (u0 a w) := measurable_const.indicator measurableSet_Ioc

theorem u1_meas : Measurable (u1 a w) :=
  (measurable_id.sub_const _).indicator measurableSet_Ioc

theorem u0_bdd (x : ℝ) : |u0 a w x| ≤ 1 := by
  unfold u0; by_cases h : x ∈ Ioc a (a+w) <;> simp [h]

theorem u1_bdd (hw : 0 < w) (x : ℝ) : |u1 a w x| ≤ w := by
  unfold u1
  by_cases h : x ∈ Ioc a (a+w)
  · rw [indicator_of_mem h, abs_le]
    constructor <;> linarith [h.1, h.2]
  · simp [h, hw.le]

theorem moment0 : ∫ x in a..(a+w), (x - (a + w/2)) = 0 := by
  simp only [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
    intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem moment2 : ∫ x in a..(a+w), (x - (a + w/2)) ^ 2 = w ^ 3 / 12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
  norm_num; ring

/-- The squared error of a line, as a square in its two coefficients. -/
theorem line_error (h : Box M P f) (hw : 0 < w) (A B : ℝ) :
    ∫ x in a..(a+w), (A / w + 12 / w ^ 3 * B * (x - (a + w/2)) - f x) ^ 2 =
      (A - ∫ x in a..(a+w), f x) ^ 2 / w +
      12 * (B - ∫ x in a..(a+w), f x * (x - (a + w/2))) ^ 2 / w ^ 3 +
      ((∫ x in a..(a+w), f x ^ 2) - (∫ x in a..(a+w), f x) ^ 2 / w -
        12 * (∫ x in a..(a+w), f x * (x - (a + w/2))) ^ 2 / w ^ 3) := by
  set m := a + w/2 with hm
  set α := A / w
  set β := 12 / w ^ 3 * B
  have i0 : IntervalIntegrable f volume a (a+w) := by
    simpa using h.intervalIntegrable (continuous_const (y := (1:ℝ))) a (a+w)
  have i1 := h.intervalIntegrable (φ := fun x => x - m) (by fun_prop) a (a+w)
  have i2 := h.sq_integrable a (a+w)
  have c1 : IntervalIntegrable (fun x : ℝ => x - m) volume a (a+w) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have c2 : IntervalIntegrable (fun x : ℝ => (x - m) ^ 2) volume a (a+w) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e : ∀ x, (α + β * (x - m) - f x) ^ 2 = α ^ 2 + 2 * α * β * (x - m) + β ^ 2 * (x - m) ^ 2 +
      f x ^ 2 - 2 * α * f x - 2 * β * (f x * (x - m)) := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub (((((intervalIntegrable_const.add (c1.const_mul _)).add
      (c2.const_mul _)).add i2).sub (i0.const_mul _))) (i1.const_mul _),
    intervalIntegral.integral_sub ((((intervalIntegrable_const.add (c1.const_mul _)).add
      (c2.const_mul _)).add i2)) (i0.const_mul _),
    intervalIntegral.integral_add (((intervalIntegrable_const.add (c1.const_mul _)).add
      (c2.const_mul _))) i2,
    intervalIntegral.integral_add ((intervalIntegrable_const.add (c1.const_mul _)))
      (c2.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (c1.const_mul _)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [moment0, moment2]
  simp only [α, β]
  field_simp
  ring

variable [Nonempty ι]

/-- **One piece.** The mean error of the fitted line. -/
theorem line_risk (h : Box M P f) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1) {c s e : ℝ}
    (he : ∫ x in a..(a+w), (c + s * (x - (a + w/2)) - f x) ^ 2 ≤ e) :
    Integrable (fun Y : ι → ℝ => ∫ x in a..(a+w), (lineFit Y a w x - f x) ^ 2)
      (Measure.pi fun _ => P) ∧
    ∫ Y : ι → ℝ, (∫ x in a..(a+w), (lineFit Y a w x - f x) ^ 2) ∂Measure.pi (fun _ => P) ≤
      e + 2 * M / Fintype.card ι := by
  have := h.prob
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have p0 : ∫ x, u0 a w x ∂P = ∫ x in a..(a+w), f x := by
    have := h.law_indicator (a := a) ha hw.le h1 fun _ => 1
    simp only [mul_one] at this
    exact this
  have p1 : ∫ x, u1 a w x ∂P = ∫ x in a..(a+w), f x * (x - (a + w/2)) :=
    h.law_indicator ha hw.le h1 _
  have hb := line_error (a := a) h hw (c * w) (s * w ^ 3 / 12)
  have hb' : ∀ x, c * w / w + 12 / w ^ 3 * (s * w ^ 3 / 12) * (x - (a + w/2)) =
    c + s * (x - (a + w/2)) := fun x => by field_simp
  simp only [hb'] at hb
  simp only [lineFit, line_error h hw]
  rw [← p0, ← p1] at hb ⊢
  set R := (∫ x in a..(a+w), f x ^ 2) - (∫ x, u0 a w x ∂P) ^ 2 / w -
        12 * (∫ x, u1 a w x ∂P) ^ 2 / w ^ 3
  have hR : R ≤ e := by
    have : 0 ≤ (c * w - ∫ x, u0 a w x ∂P) ^ 2 / w := by positivity
    have : 0 ≤ 12 * (s * w ^ 3 / 12 - ∫ x, u1 a w x ∂P) ^ 2 / w ^ 3 := by positivity
    linarith
  have hi : ∀ {φ : ℝ → ℝ} {B : ℝ}, Measurable φ → 0 ≤ B → (∀ x, |φ x| ≤ B) →
      Integrable (fun Y : ι → ℝ => (emp Y φ - ∫ x, φ x ∂P) ^ 2)
        (Measure.pi fun _ => P) := fun {φ B} h1 h2 h3 => by
    have : MemLp (fun Y : ι → ℝ => emp Y φ) 2 (Measure.pi fun _ => P) :=
      .of_bound (measurable_emp (φ := fun _ => φ) measurable_id
        (h1.comp measurable_snd)).aestronglyMeasurable B (ae_of_all _ (abs_emp_le h2 h3))
    exact (this.sub (memLp_const _)).integrable_sq
  have j0 := hi (u0_meas (a := a) (w := w)) zero_le_one u0_bdd
  have j1 := hi (u1_meas (a := a) (w := w)) hw.le (u1_bdd hw)
  have v0 := emp_var (ι := ι) (P := P) (u0_meas (a := a) (w := w)) u0_bdd
  have v1 := emp_var (ι := ι) (P := P) (u1_meas (a := a) (w := w)) (u1_bdd hw)
  have q0 : ∫ x, u0 a w x ^ 2 ∂P ≤ M * w := by
    have e1 : ∀ x, u0 a w x ^ 2 = (Ioc a (a+w)).indicator (fun _ => (1:ℝ)) x := fun x => by
      unfold u0; by_cases hx : x ∈ Ioc a (a+w) <;> simp [hx]
    simp only [e1]
    rw [h.law_indicator ha hw.le h1]
    refine (intervalIntegral.integral_mono_on (g := fun _ => M) (by linarith)
      (h.intervalIntegrable continuous_const _ _) intervalIntegrable_const
      fun x _ => by simpa using h.le x).trans_eq ?_
    simp; ring
  have q1 : ∫ x, u1 a w x ^ 2 ∂P ≤ M * (w ^ 3 / 12) := by
    have e1 : ∀ x, u1 a w x ^ 2 = (Ioc a (a+w)).indicator (fun x => (x - (a + w/2)) ^ 2) x :=
      fun x => by unfold u1; by_cases hx : x ∈ Ioc a (a+w) <;> simp [hx]
    simp only [e1]
    rw [h.law_indicator ha hw.le h1, ← moment2 (a := a), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      (h.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun x _ => mul_le_mul_of_nonneg_right (h.le x) (sq_nonneg _)
  have k0 := j0.div_const w
  have k1 := (j1.const_mul 12).div_const (w ^ 3)
  refine ⟨(k0.add k1).add (integrable_const R), ?_⟩
  have e1 := integral_add (k0.add k1) (integrable_const R)
  have e2 := integral_add k0 k1
  simp only [Pi.add_apply] at e1
  rw [e1, e2, integral_div, integral_div, integral_const_mul]
  have r0 := div_le_div_of_nonneg_right (v0.trans (div_le_div_of_nonneg_right q0 hc.le)) hw.le
  have r1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (v1.trans (div_le_div_of_nonneg_right q1 hc.le)) (by norm_num : (0:ℝ) ≤ 12))
    (pow_pos hw 3).le
  have s0 : M * w / Fintype.card ι / w = M / Fintype.card ι := by field_simp
  have s1 : 12 * (M * (w ^ 3 / 12) / Fintype.card ι) / w ^ 3 = M / Fintype.card ι := by field_simp
  rw [s0] at r0
  rw [s1] at r1
  have s2 : 2 * M / Fintype.card ι = M / Fintype.card ι + M / Fintype.card ι := by ring
  simp only [integral_const, probReal_univ, one_smul]
  linarith

end OracleCount.JumpRisk
