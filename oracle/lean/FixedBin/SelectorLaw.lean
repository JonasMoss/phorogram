module

public import FixedBin.BrownianTest
public import FixedBin.Rates
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! Joint limit of the winning cut and the local displacements, as in
oracle/note/fixed-bin/README.md, “Different orders at the winning cut”. -/

open MeasureTheory ProbabilityTheory BoundedContinuousFunction Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin
open HistogramAIC.Linear

/-- Cut and both empirical heights, centered and scaled at s. -/
def displacement (T : Sequence) (s : ℝ) (n : ℕ) (X : Data n) :=
  scaled n s (leftCDF X (T n X)) (T n X)

def markedTest (T : Sequence) (s : ℝ) (g : ℝ × ℝ × ℝ →ᵇ ℝ) (n : ℕ) : Data n → ℝ :=
  {X | selected T n X = s}.indicator (fun X => g (displacement T s n X))

/-- The mass of the event that s wins is included in each expectation. -/
def MarkedLimit (T : Sequence) (s : ℝ) : Prop :=
  ∀ g : ℝ × ℝ × ℝ →ᵇ ℝ, Tendsto (fun n => ∫ X, markedTest T s g n X ∂samples n) atTop
    (𝓝 ((∫ p, g (tangent s (location s p)) ∂law) / 2))

def joint (T : Sequence) (n : ℕ) (X : Data n) :=
  (selected T n X, displacement T (selected T n X) n X)

/-- A fair coin independent of a two-sided Brownian path. -/
def jointLaw : Measure (Bool × Pair) :=
  (bernoulliMeasure true false ⟨1/2, by norm_num⟩).prod law

instance : IsProbabilityMeasure jointLaw := by unfold jointLaw; infer_instance

def jointLimit (z : Bool × Pair) : ℝ × ℝ × ℝ × ℝ :=
  if z.1 then (first, tangent first (location first z.2))
  else (second, tangent second (location second z.2))

variable {T : Sequence} {n : ℕ}

theorem measurable_displacement (hm : Measurable (T n)) (s : ℝ) :
    Measurable (displacement T s n) := by
  have := measurable_leftCDF hm
  unfold displacement scaled
  fun_prop

theorem measurable_markedTest (hm : Measurable (T n)) (s : ℝ) (g : ℝ × ℝ × ℝ →ᵇ ℝ) :
    Measurable (markedTest T s g n) :=
  (g.continuous.measurable.comp (measurable_displacement hm s)).indicator
    (measurableSet_eq_fun (measurable_near.comp hm) measurable_const)

theorem integrable_markedTest (hm : Measurable (T n)) (s : ℝ) (g : ℝ × ℝ × ℝ →ᵇ ℝ) :
    Integrable (markedTest T s g n) (samples n) := by
  refine Integrable.of_bound (measurable_markedTest hm s g).aestronglyMeasurable ‖g‖ ?_
  filter_upwards with X
  unfold markedTest Set.indicator
  split
  · exact g.norm_coe_le_norm _
  · simp

theorem measurable_joint (hm : Measurable (T n)) : Measurable (joint T n) := by
  have hs : Measurable (selected T n) := measurable_near.comp hm
  have he : (fun X => displacement T (selected T n X) n X) =
      (fun X => if selected T n X = first then displacement T first n X
        else displacement T second n X) := by
    funext X
    by_cases h : selected T n X = first
    · simp [h]
    · have hc : selected T n X = first ∨ selected T n X = second := near_cases _
      rw [ite_eq_right h, hc.resolve_left h]
  refine hs.prodMk ?_
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const)
    (measurable_displacement hm first) (measurable_displacement hm second)

theorem aemeasurable_jointLimit : AEMeasurable jointLimit jointLaw := by
  have hx {s : ℝ} (hs : s = first ∨ s = second) :
      AEMeasurable (fun z : Bool × Pair => (s, tangent s (location s z.2))) jointLaw :=
    (aemeasurable_const.prodMk ((continuous_tangent s).measurable.comp_aemeasurable
      (aemeasurable_location hs))).comp_snd
  have h₁ := hx (Or.inl rfl)
  have h₂ := hx (Or.inr rfl)
  have hE : MeasurableSet {z : Bool × Pair | z.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hj : Measurable (fun z : Bool × Pair => if z.1 then h₁.mk _ z else h₂.mk _ z) :=
    Measurable.ite hE h₁.measurable_mk h₂.measurable_mk
  refine hj.aemeasurable.congr ?_
  filter_upwards [h₁.ae_eq_mk, h₂.ae_eq_mk] with z hz hz'
  simp only [jointLimit, ← hz, ← hz']

/-- Combining the marked tests yields weak convergence of the whole vector,
including the selected center and the two fitted heights. -/
theorem selector_law (hm : ∀ n, Measurable (T n))
    (h₁ : MarkedLimit T first) (h₂ : MarkedLimit T second) :
    TendstoInDistribution (joint T) atTop jointLimit samples jointLaw := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (measurable_joint (hm n)).aemeasurable) aemeasurable_jointLimit).mpr ?_
  intro g
  let test (s : ℝ) : ℝ × ℝ × ℝ →ᵇ ℝ :=
    g.compContinuous ⟨fun y => (s,y), continuous_const.prodMk continuous_id⟩
  have lhs (n : ℕ) : (∫ X, g (joint T n X) ∂samples n) =
      (∫ X, markedTest T first (test first) n X ∂samples n) +
      (∫ X, markedTest T second (test second) n X ∂samples n) := by
    rw [← integral_add (integrable_markedTest (hm n) _ _) (integrable_markedTest (hm n) _ _)]
    apply integral_congr_ae
    filter_upwards with X
    have hc : selected T n X = first ∨ selected T n X = second := near_cases _
    rcases hc with h | h <;>
      simp [joint, markedTest, Set.indicator, h, test, show first ≠ second by norm_num [first,second],
        show second ≠ first by norm_num [first,second]]
  have hi : Integrable (fun z => g (jointLimit z)) jointLaw :=
    Integrable.of_bound (g.continuous.measurable.comp_aemeasurable
      aemeasurable_jointLimit).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun _ => g.norm_coe_le_norm _)
  simp_rw [lhs]
  rw [jointLaw, integral_prod _ hi, integral_bernoulliMeasure]
  simp only [jointLimit, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
  convert (h₁ (test first)).add (h₂ (test second)) using 2
  simp only [test, compContinuous_apply, ContinuousMap.coe_mk]
  ring

end OracleCount.FixedBin
