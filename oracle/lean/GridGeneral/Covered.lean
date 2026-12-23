module

public import SharpRisk.Average

/-! # The share of sites with a random property

A i is an event for each site i, and a point x of [0,1] has the site ⌊Gx⌋. The measure of the points
whose site has the property is a random variable. Its mean and second moment are integrals of
probabilities over one and two points. The last lemma is dominated convergence for upper bounds. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Fubini for the indicator of a set S. -/
theorem slice_mean (ν : Measure T) [IsFiniteMeasure ν] {S : Set (T × Ω)} (hS : MeasurableSet S) :
    ∫ ω, ∫ t, S.indicator 1 (t, ω) ∂ν ∂μ = ∫ t, μ.real {ω | (t, ω) ∈ S} ∂ν := by
  have hi : Integrable (S.indicator (1 : T × Ω → ℝ)) (ν.prod μ) :=
    (integrable_const (1:ℝ)).indicator hS
  rw [← integral_integral_swap (f := fun t ω => S.indicator (1 : T × Ω → ℝ) (t, ω)) hi]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  exact integral_indicator_one (hS.preimage measurable_prodMk_left)

/-- Share of the points, with respect to ν, whose site has the property. -/
def share (ν : Measure ℝ) (A : ℕ → Set Ω) (G : ℕ) (ω : Ω) : ℝ :=
  ∫ x, (A ⌊(G:ℝ)*x⌋₊).indicator 1 ω ∂ν

theorem site_set {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (G : ℕ) :
    MeasurableSet {p : ℝ × Ω | p.2 ∈ A ⌊(G:ℝ)*p.1⌋₊} := by
  have h : {p : ℝ × Ω | p.2 ∈ A ⌊(G:ℝ)*p.1⌋₊} = ⋃ i, {x : ℝ | ⌊(G:ℝ)*x⌋₊ = i} ×ˢ A i := by
    ext p; simp
  rw [h]
  have hm : Measurable fun x : ℝ => ⌊(G:ℝ)*x⌋₊ := Nat.measurable_floor.comp (by fun_prop)
  exact MeasurableSet.iUnion fun i => (hm (measurableSet_singleton i)).prod (hA i)

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {A : ℕ → Set Ω}

theorem share_mean (hA : ∀ i, MeasurableSet (A i)) (G : ℕ) :
    ∫ ω, share ν A G ω ∂μ = ∫ x, μ.real (A ⌊(G:ℝ)*x⌋₊) ∂ν := slice_mean ν (site_set hA G)

theorem share_sq_mean (hA : ∀ i, MeasurableSet (A i)) (G : ℕ) :
    ∫ ω, share ν A G ω ^ 2 ∂μ =
      ∫ p : ℝ × ℝ, μ.real (A ⌊(G:ℝ)*p.1⌋₊ ∩ A ⌊(G:ℝ)*p.2⌋₊) ∂ν.prod ν := by
  let S : Set ((ℝ × ℝ) × Ω) := {q | q.2 ∈ A ⌊(G:ℝ)*q.1.1⌋₊} ∩ {q | q.2 ∈ A ⌊(G:ℝ)*q.1.2⌋₊}
  have hS : MeasurableSet S :=
    ((site_set hA G).preimage (by fun_prop : Measurable fun q : (ℝ × ℝ) × Ω => (q.1.1, q.2))).inter
      ((site_set hA G).preimage (by fun_prop : Measurable fun q : (ℝ × ℝ) × Ω => (q.1.2, q.2)))
  have h := slice_mean (μ := μ) (ν.prod ν) hS
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h
  dsimp only [share]
  rw [pow_two, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases h1 : ω ∈ A ⌊(G:ℝ)*p.1⌋₊ <;> by_cases h2 : ω ∈ A ⌊(G:ℝ)*p.2⌋₊ <;>
    simp [S, indicator, h1, h2]

theorem share_measurable (hA : ∀ i, MeasurableSet (A i)) (G : ℕ) :
    AEStronglyMeasurable (share ν A G) μ := by
  have hi : Integrable (({p : ℝ × Ω | p.2 ∈ A ⌊(G:ℝ)*p.1⌋₊}).indicator (1 : ℝ × Ω → ℝ))
      (ν.prod μ) := (integrable_const (1:ℝ)).indicator (site_set hA G)
  exact hi.integral_prod_right.aestronglyMeasurable

omit [MeasurableSpace Ω] in
theorem share_nonneg (ν : Measure ℝ) (A : ℕ → Set Ω) (G : ℕ) (ω : Ω) : 0 ≤ share ν A G ω :=
  integral_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem site_integrable (hA : ∀ i, MeasurableSet (A i)) (G : ℕ) (ω : Ω) :
    Integrable (fun x : ℝ => (A ⌊(G:ℝ)*x⌋₊).indicator (1 : Ω → ℝ) ω) ν :=
  (integrable_const (1:ℝ)).indicator ((site_set hA G).preimage (measurable_prodMk_right (y := ω)))

omit [MeasurableSpace Ω] in
/-- The share with respect to the uniform law is the fraction of the sites. -/
theorem share_unit (A : ℕ → Set Ω) {G : ℕ} (hG : 0 < G) (ω : Ω) : share unitVol A G ω =
    (∑ i ∈ Finset.range G, (A i).indicator 1 ω) / G :=
  step_integral (fun i => (A i).indicator 1 ω) hG

/-- Dominated convergence for upper bounds. -/
theorem upper_mean {ν : Measure T} [IsFiniteMeasure ν] {F : ℕ → T → ℝ} {C : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) ν) (hC : ∀ n, ∀ᵐ t ∂ν, |F n t| ≤ C)
    (h : ∀ᵐ t ∂ν, ∀ ε > 0, ∀ᶠ n in atTop, F n t < ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫ t, F n t ∂ν < ε := by
  have h1 : Tendsto (fun n => ∫ t, max (F n t) 0 ∂ν) atTop (𝓝 (∫ _, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hF n).sup aestronglyMeasurable_const) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hC n] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans ht) ((abs_nonneg _).trans ht)
    · filter_upwards [h] with t ht
      refine tendsto_order.2 ⟨fun u hu => Eventually.of_forall fun n =>
        hu.trans_le (le_max_right _ _), fun u hu => ?_⟩
      exact (ht u hu).mono fun n h => max_lt h hu
  rw [integral_zero] at h1
  filter_upwards [h1.eventually_lt_const hε] with n hn
  have hi : Integrable (F n) ν := (integrable_const C).mono' (hF n) (hC n)
  exact (integral_mono hi (hi.sup (integrable_const _)) fun t => le_max_left _ _).trans_lt hn

end OracleCount.GridGeneral
