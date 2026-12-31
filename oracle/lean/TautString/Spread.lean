module

public import TautString.Pair

/-! # Averages of asymptotically independent events do not vary

`spread_small`: let V be an integral of indicators over a space of points. If the events of two
points are asymptotically independent for almost all pairs of points, then E|V - EV| → 0. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν] {Ω : ℕ → Type*}
  [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {E : (n : ℕ) → Set (Ω n × Z)} {w : Z → ℝ}

/-- The weight of the points whose event occurs. -/
def total (ν : Measure Z) (w : Z → ℝ) {Ω : Type*} (E : Set (Ω × Z)) (ω : Ω) : ℝ :=
  ∫ z, w z * E.indicator (fun _ => (1:ℝ)) (ω, z) ∂ν

/-- The events of the points z and z'. -/
def both {Ω : Type*} (E : Set (Ω × Z)) (p : Z × Z) : Set Ω := {ω | (ω, p.1) ∈ E ∧ (ω, p.2) ∈ E}

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Set (Ω × Z)}

theorem total_int (hE : MeasurableSet E) (hw : Integrable w ν) :
    Integrable (fun p : Ω × Z => w p.2 * E.indicator (fun _ => (1:ℝ)) p) (P.prod ν) := by
  refine (hw.comp_snd P).mono ((hw.comp_snd P).aestronglyMeasurable.mul
    (measurable_const.indicator hE).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  by_cases h : p ∈ E <;> simp [h]

theorem col_event (hE : MeasurableSet E) (z : Z) : MeasurableSet {ω | (ω, z) ∈ E} :=
  measurable_prodMk_right hE

/-- The mean and the second moment. -/
theorem total_moments (hE : MeasurableSet E) (hw : Integrable w ν) :
    ∫ ω, total ν w E ω ∂P = ∫ z, w z * P.real {ω | (ω, z) ∈ E} ∂ν ∧
    Integrable (fun ω => total ν w E ω ^ 2) P ∧
    ∫ ω, total ν w E ω ^ 2 ∂P = ∫ p, w p.1 * w p.2 * P.real (both E p) ∂ν.prod ν := by
  have e1 {A : Set Ω} (hA : MeasurableSet A) : ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂P = P.real A := by
    rw [integral_indicator_const _ hA]; simp
  have hE2 : MeasurableSet {q : Ω × (Z × Z) | (q.1, q.2.1) ∈ E ∧ (q.1, q.2.2) ∈ E} :=
    ((by fun_prop : Measurable fun q : Ω × (Z × Z) => (q.1, q.2.1)) hE).inter
      ((by fun_prop : Measurable fun q : Ω × (Z × Z) => (q.1, q.2.2)) hE)
  have hw2 : Integrable (fun p : Z × Z => w p.1 * w p.2) (ν.prod ν) := hw.mul_prod hw
  have i2 := total_int (P := P) hE2 hw2
  have sq (ω : Ω) : total ν w E ω ^ 2 = ∫ p : Z × Z, w p.1 * w p.2 *
      {q : Ω × (Z × Z) | (q.1, q.2.1) ∈ E ∧ (q.1, q.2.2) ∈ E}.indicator (fun _ => (1:ℝ)) (ω, p)
        ∂ν.prod ν := by
    rw [pow_two, total, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    by_cases h1 : (ω, p.1) ∈ E <;> by_cases h2 : (ω, p.2) ∈ E <;> simp [indicator, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · unfold total
    rw [integral_integral_swap (total_int hE hw)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    rw [integral_const_mul, ← e1 (col_event hE z)]; rfl
  · simp only [sq]; exact i2.integral_prod_left
  · simp only [sq]
    rw [integral_integral_swap i2]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    beta_reduce
    have h : MeasurableSet (both E p) := (col_event hE p.1).inter (col_event hE p.2)
    rw [integral_const_mul, ← e1 h]; rfl

end

/-- **An average of asymptotically independent events is close to its mean.** -/
theorem spread_small (hE : ∀ᶠ n in atTop, MeasurableSet (E n)) (hw : Integrable w ν)
    (hc : ∀ᵐ p ∂ν.prod ν, Tendsto (fun n => (P n).real (both (E n) p) -
      (P n).real {ω | (ω, p.1) ∈ E n} * (P n).real {ω | (ω, p.2) ∈ E n}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |total ν w (E n) ω - ∫ ω', total ν w (E n) ω' ∂P n| ∂P n) atTop
      (𝓝 0) := by
  have hw2 : Integrable (fun p : Z × Z => w p.1 * w p.2) (ν.prod ν) := hw.mul_prod hw
  let c (n : ℕ) (p : Z × Z) : ℝ := (P n).real (both (E n) p) -
    (P n).real {ω | (ω, p.1) ∈ E n} * (P n).real {ω | (ω, p.2) ∈ E n}
  have m1 : ∀ᶠ n in atTop, Measurable (fun z => (P n).real {ω | (ω, z) ∈ E n}) ∧
      Measurable (fun p => (P n).real (both (E n) p)) := by
    filter_upwards [hE] with n h
    refine ⟨(measurable_measure_prodMk_right h).ennreal_toReal, ?_⟩
    have hE2 : MeasurableSet {q : Ω n × (Z × Z) | (q.1, q.2.1) ∈ E n ∧ (q.1, q.2.2) ∈ E n} :=
      ((by fun_prop : Measurable fun q : Ω n × (Z × Z) => (q.1, q.2.1)) h).inter
        ((by fun_prop : Measurable fun q : Ω n × (Z × Z) => (q.1, q.2.2)) h)
    exact (measurable_measure_prodMk_right hE2).ennreal_toReal
  have hb (n : ℕ) (p : Z × Z) : |c n p| ≤ 1 := by
    have a1 : (P n).real (both (E n) p) ≤ 1 := measureReal_le_one
    have a2 : 0 ≤ (P n).real (both (E n) p) := measureReal_nonneg
    have a3 : (P n).real {ω | (ω, p.1) ∈ E n} ≤ 1 := measureReal_le_one
    have a4 : 0 ≤ (P n).real {ω | (ω, p.1) ∈ E n} := measureReal_nonneg
    have a5 : (P n).real {ω | (ω, p.2) ∈ E n} ≤ 1 := measureReal_le_one
    have a6 : 0 ≤ (P n).real {ω | (ω, p.2) ∈ E n} := measureReal_nonneg
    simp only [c]; rw [abs_le]; constructor <;> nlinarith
  have h1 : Tendsto (fun n => ∫ p, w p.1 * w p.2 * c n p ∂ν.prod ν) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := ν.prod ν) (l := atTop)
      (F := fun n p => w p.1 * w p.2 * c n p) (f := fun _ => 0) (fun p => ‖w p.1 * w p.2‖)
      (m1.mono fun n h => hw2.aestronglyMeasurable.mul (h.2.sub ((h.1.comp measurable_fst).mul
        (h.1.comp measurable_snd))).aestronglyMeasurable)
      (.of_forall fun n => ae_of_all _ fun p => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb n p)) hw2.norm
      (hc.mono fun p h => by simpa using h.const_mul (w p.1 * w p.2))
    simpa using this
  -- the variance
  have h2 : ∀ᶠ n in atTop, Integrable (total ν w (E n)) (P n) ∧
      Integrable (fun ω => (total ν w (E n) ω - ∫ ω', total ν w (E n) ω' ∂P n)^2) (P n) ∧
      ∫ ω, (total ν w (E n) ω - ∫ ω', total ν w (E n) ω' ∂P n)^2 ∂P n =
        ∫ p, w p.1 * w p.2 * c n p ∂ν.prod ν := by
    filter_upwards [hE, m1] with n h ⟨m2, m3⟩
    obtain ⟨t1, t2, t3⟩ := total_moments (P := P n) h hw
    have i1 : Integrable (total ν w (E n)) (P n) := (total_int h hw).integral_prod_left
    set m := ∫ ω, total ν w (E n) ω ∂P n
    have e (ω : Ω n) : (total ν w (E n) ω - m)^2 = total ν w (E n) ω ^2 - 2*m*total ν w (E n) ω + m^2 := by
      ring
    have j : Integrable (fun ω => total ν w (E n) ω ^2 - 2*m*total ν w (E n) ω) (P n) :=
      t2.sub (i1.const_mul _)
    refine ⟨i1, by simp only [e]; exact j.add (integrable_const _), ?_⟩
    simp only [e]
    rw [integral_add j (integrable_const _), integral_sub t2 (i1.const_mul _), integral_const_mul, t3]
    have hm2 : m^2 = ∫ p : Z × Z, w p.1 * w p.2 * ((P n).real {ω | (ω, p.1) ∈ E n} *
        (P n).real {ω | (ω, p.2) ∈ E n}) ∂ν.prod ν := by
      rw [pow_two, t1, ← integral_prod_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by ring)
    have bd {q : Z × Z → ℝ} (hq : Measurable q) (h1 : ∀ p, |q p| ≤ 1) :
        Integrable (fun p => w p.1 * w p.2 * q p) (ν.prod ν) :=
      hw2.mono (hw2.aestronglyMeasurable.mul hq.aestronglyMeasurable) (ae_of_all _ fun p => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h1 p))
    have b1 (A : Set (Ω n)) : |(P n).real A| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have b2 := bd m3 fun p => b1 _
    have b3 := bd ((m2.comp measurable_fst).mul (m2.comp measurable_snd)) fun p => by
      simp only [Pi.mul_apply, Function.comp]; rw [abs_mul]
      exact (mul_le_mul (b1 _) (b1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    simp only [Pi.mul_apply, Function.comp] at b3
    have e3 : ∫ p, w p.1 * w p.2 * c n p ∂ν.prod ν =
        ∫ p, w p.1 * w p.2 * (P n).real (both (E n) p) ∂ν.prod ν - m^2 := by
      rw [hm2, ← integral_sub b2 b3]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only [c]; ring)
    rw [e3]; simp only [integral_const, probReal_univ, one_smul]; change _ - 2*m*m + m^2 = _; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h2, h1.eventually_lt_const (show 0 < ε^2/2 by positivity)] with n ⟨i1, i2, h3⟩ h4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  set m := ∫ ω, total ν w (E n) ω ∂P n
  have h5 : ∫ ω, |total ν w (E n) ω - m| ∂P n ≤
      ∫ ω, (ε/2 + (total ν w (E n) ω - m)^2/(2*ε)) ∂P n := by
    refine integral_mono (i1.sub (integrable_const _)).abs ((integrable_const _).add
      (i2.div_const _)) fun ω => ?_
    beta_reduce
    have : ε/2 + (total ν w (E n) ω - m)^2/(2*ε) - |total ν w (E n) ω - m| =
        (|total ν w (E n) ω - m| - ε)^2/(2*ε) := by
      rw [← sq_abs (total ν w (E n) ω - m)]; field_simp; ring
    have h6 : 0 ≤ (|total ν w (E n) ω - m| - ε)^2/(2*ε) := by positivity
    linarith
  rw [integral_add (integrable_const _) (i2.div_const _),
    integral_div (2*ε) (fun ω => (total ν w (E n) ω - m)^2), h3] at h5
  simp only [integral_const, probReal_univ, one_smul] at h5
  have h7 : (∫ p, w p.1 * w p.2 * c n p ∂ν.prod ν)/(2*ε) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

end OracleCount.TautString
