module

public import SquareRisk.Pilot.CellRisk
public import SquareRisk.Pilot.Detail

/-! # Lines with a threshold

`lines K Y` is the least squares line of the sample Y on (0,1], plus the steps of its least squares
lines on all dyadic parts down to the length 2^(-depth). A step on a part of length at most
2^(-start) is used only if its squared norm is at least the price (`used?`).

`lines_error`: its squared distance to f is a sum over the dyadic parts. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk GeneralPilot
variable {f : ℝ → ℝ} {m : ℕ} {K a w : ℝ} {k : ℕ}

/-- The two step functions of a piece, set to zero elsewhere. -/
def H1 (a w : ℝ) : ℝ → ℝ := (Ioc a (a+w)).indicator (h1 a w)
def H2 (a w : ℝ) : ℝ → ℝ := (Ioc a (a+w)).indicator (h2 a w)

theorem h1_meas (a w : ℝ) : Measurable (h1 a w) := by
  unfold h1
  exact (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)).const_mul _

theorem h2_meas (a w : ℝ) : Measurable (h2 a w) := by
  unfold h2
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

theorem H1_meas (a w : ℝ) : Measurable (H1 a w) := (h1_meas a w).indicator measurableSet_Ioc
theorem H2_meas (a w : ℝ) : Measurable (H2 a w) := (h2_meas a w).indicator measurableSet_Ioc

theorem H2_on (hw : 0 < w) : On (Ioc a (a+w)) (H2 a w) := fun x => by
  unfold H2
  by_cases h : x ∈ Ioc a (a+w)
  · simp only [indicator_of_mem h]
    obtain ⟨h3, h4⟩ := h
    have e : 6 * (x - (a + w/2)) / w * w = 6 * (x - (a + w/2)) := by field_simp
    rw [h2, abs_le]
    split_ifs with h5
    · constructor <;> nlinarith
    · have h5 := not_le.mp h5
      constructor <;> nlinarith
  · simp [h]

theorem H1_on (hw : 0 < w) : On (Ioc a (a+w)) (H1 a w) := fun x => by
  unfold H1
  by_cases h : x ∈ Ioc a (a+w)
  · simp only [indicator_of_mem h]
    obtain ⟨h3, h4⟩ := h
    have e : 4 * (x - (a + w/2)) / w * w = 4 * (x - (a + w/2)) := by field_simp
    have hs : √(3:ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have key : |if x ≤ a + w/2 then -(4 * (x - (a + w/2)) / w) - 1
        else 4 * (x - (a + w/2)) / w - 1| ≤ 1 := by
      rw [abs_le]
      split_ifs with h5
      · constructor <;> nlinarith
      · have h5 := not_le.mp h5
        constructor <;> nlinarith
    rw [h1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs key (abs_nonneg _) two_pos.le
  · simp [h]

/-- The number 1/(m^(4/3) w²). -/
def rate (m : ℕ) (w : ℝ) : ℝ := 1 / ((m:ℝ) ^ (4/3:ℝ) * w ^ 2)

theorem rate_nonneg (m : ℕ) (w : ℝ) : 0 ≤ rate m w := by unfold rate; positivity

/-- **The condition for a step**: the piece is long, or the step is large. -/
def Keep (k : ℕ) (Y : Fin m → ℝ) (a w : ℝ) : Prop := (1/2:ℝ) ^ start k m < w ∨
  pr k (rate m w) (num (Ioc a (a+w)) Y) ≤ tot (H1 a w) Y ^ 2 + tot (H2 a w) Y ^ 2

open Classical in
/-- The coefficients of the steps that are used. -/
def coef (k : ℕ) (Y : Fin m → ℝ) (a w : ℝ) : ℝ × ℝ :=
  if Keep k Y a w then (tot (H1 a w) Y / m, tot (H2 a w) Y / m) else (0, 0)

/-- The last level. -/
def depth (m : ℕ) : ℕ := 2 * (Nat.log 2 m + 1) + 1

/-- **Lines with a threshold.** -/
def lines (k : ℕ) (Y : Fin m → ℝ) (x : ℝ) : ℝ :=
  lineFit Y 0 1 x + det (coef k Y) (depth m) 0 1 x

theorem keep_meas (k : ℕ) (a w : ℝ) : MeasurableSet {Y : Fin m → ℝ | Keep k Y a w} := by
  have e1 := tot_meas (m := m) (H1_meas a w)
  have e2 := tot_meas (m := m) (H2_meas a w)
  have e3 := num_meas (m := m) (measurableSet_Ioc (a := a) (b := a+w))
  have e4 : Measurable fun Y : Fin m → ℝ => pr k (rate m w) (num (Ioc a (a+w)) Y) := by
    unfold pr; fun_prop
  exact (MeasurableSet.const _).union (measurableSet_le e4 ((e1.pow_const 2).add (e2.pow_const 2)))

theorem coef_meas (k : ℕ) (a w : ℝ) : Measurable fun Y : Fin m → ℝ => coef k Y a w := by
  classical
  unfold coef
  exact Measurable.ite (keep_meas k a w)
    (((tot_meas (H1_meas a w)).div_const _).prodMk ((tot_meas (H2_meas a w)).div_const _))
    measurable_const

theorem det_meas (k : ℕ) : ∀ (d : ℕ) (a w : ℝ),
    Measurable fun p : (Fin m → ℝ) × ℝ => det (coef k p.1) d a w p.2
  | 0, _, _ => measurable_const
  | d+1, a, w => by
      have e1 : Measurable fun p : (Fin m → ℝ) × ℝ => coef k p.1 a w :=
        (coef_meas k a w).comp measurable_fst
      have e2 : Measurable fun p : (Fin m → ℝ) × ℝ => h1 a w p.2 :=
        (h1_meas a w).comp measurable_snd
      have e3 : Measurable fun p : (Fin m → ℝ) × ℝ => h2 a w p.2 :=
        (h2_meas a w).comp measurable_snd
      have e4 : Measurable fun p : (Fin m → ℝ) × ℝ =>
          stp a w (coef k p.1 a w).1 (coef k p.1 a w).2 p.2 :=
        ((e1.fst.mul e2).add (e1.snd.mul e3)).div_const w
      exact e4.add (Measurable.ite (measurableSet_le measurable_snd measurable_const)
        (det_meas k d a (w/2)) (det_meas k d (a + w/2) (w/2)))

theorem lines_meas (k : ℕ) : Measurable (Function.uncurry (lines (m := m) k)) :=
  (measurable_lineFit 0 1).add (det_meas k (depth m) 0 1)

/-! ### Densities -/

theorem _root_.OracleCount.SquareRisk.QDens.sq_memLp (h : QDens f) : MemLp f 2 unitVol := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  exact h.four.mono_exponent (by norm_num)

theorem _root_.OracleCount.SquareRisk.QDens.nice (h : QDens f) : Nice f := fun a b ha hab hb => by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have h2 := h.sq_memLp
  have hs : Ioc a b ⊆ Ioc 0 1 := Ioc_subset_Ioc ha hb
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ⟨IntegrableOn.mono_set (h2.integrable (by norm_num)) hs,
    IntegrableOn.mono_set h2.integrable_sq hs⟩

theorem _root_.OracleCount.SquareRisk.QDens.law (h : QDens f) : IsProbabilityMeasure (densLaw f) := by
  refine ⟨?_⟩
  rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ h.nonneg),
    ← intervalIntegral.integral_of_le zero_le_one, h.mass, ENNReal.ofReal_one]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (h.nice 0 1 le_rfl zero_le_one le_rfl).1

/-- Means under the law of f. -/
theorem law_int (h : QDens f) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂densLaw f = ∫ x in (0:ℝ)..1, f x * φ x := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le zero_le_one]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem law_piece (h : QDens f) (ha : 0 ≤ a) (hw : 0 ≤ w) (hb : a + w ≤ 1) (φ : ℝ → ℝ) :
    ∫ x, (Ioc a (a+w)).indicator φ x ∂densLaw f = ∫ x in a..(a+w), f x * φ x := by
  rw [law_int h, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by linarith)]
  have e : ∀ x, f x * (Ioc a (a+w)).indicator φ x =
      (Ioc a (a+w)).indicator (fun x => f x * φ x) x := fun x => by
    by_cases hx : x ∈ Ioc a (a+w) <;> simp [hx]
  simp only [e]
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc ha hb)]

theorem law_mass (h : QDens f) (ha : 0 ≤ a) (hw : 0 ≤ w) (hb : a + w ≤ 1) :
    (densLaw f).real (Ioc a (a+w)) = mo0 f a w := by
  have := law_piece h ha hw hb fun _ => 1
  rw [one_int measurableSet_Ioc] at this
  simpa [mo0] using this

/-- **The error of the lines**, for a given sample. -/
theorem lines_error (h : QDens f) (k : ℕ) (Y : Fin m → ℝ) :
    IntervalIntegrable (fun x => (lines k Y x - f x) ^ 2) volume 0 1 ∧
    sqDist (lines k Y) f = (emp Y (u0 0 1) - ∫ x, u0 0 1 x ∂densLaw f) ^ 2 +
      12 * (emp Y (u1 0 1) - ∫ x, u1 0 1 x ∂densLaw f) ^ 2 +
      tr (gap f (coef k Y)) (rss f) (depth m) 0 1 := by
  obtain ⟨p, q⟩ := det_error h.nice (coef k Y) (depth m) le_rfl one_pos (zero_add _).le
  obtain ⟨-, l2, -, -, l5⟩ := p.line zero_le_one (u := fun x => lines k Y x - f x)
    (A := emp Y (u0 0 1) - mo0 f 0 1) (B := 12 * (emp Y (u1 0 1) - mo1 f 0 1))
    fun x _ => by simp only [lines, lineFit, rs]; ring
  have e0 : ∫ x, u0 0 1 x ∂densLaw f = mo0 f 0 1 := by
    have := law_piece h le_rfl zero_le_one (zero_add _).le fun _ => 1
    simpa [mo0, u0] using this
  have e1 : ∫ x, u1 0 1 x ∂densLaw f = mo1 f 0 1 :=
    law_piece h le_rfl zero_le_one (zero_add _).le _
  rw [q] at l5
  rw [e0, e1]
  simp only [zero_add] at l2 l5
  exact ⟨l2, by rw [sqDist, l5]; ring⟩

end OracleCount.SquareRisk.Pilot
