module

public import FixedBin.Signed
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

/-! # Conditioning on the winner

See oracle/note/fixed-bin/README.md, “Conditional cut and height laws in Lean”.
A constant test gives the normalizing probability. Since it tends to 1/2,
the convention on null winning events is irrelevant to the limit. -/

open MeasureTheory ProbabilityTheory Set Filter Topology BoundedContinuousFunction
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin
open HistogramAIC.Linear (law)

variable {T : Sequence} {s : ℝ}

def wins (T : Sequence) (s : ℝ) (n : ℕ) : Set (Data n) := {x | selected T n x = s}

/-- Use the original law at sample sizes for which conditioning is undefined.
Mathlib's distributional convergence requires probability measures at every n. -/
def givenWinner (T : Sequence) (s : ℝ) (n : ℕ) : Measure (Data n) :=
  if (samples n) (wins T s n) = 0 then samples n
  else ProbabilityTheory.cond (samples n) (wins T s n)

instance (T : Sequence) (s : ℝ) (n : ℕ) : IsProbabilityMeasure (givenWinner T s n) := by
  unfold givenWinner
  split
  · infer_instance
  · exact cond_isProbabilityMeasure ‹_›

private theorem wins_meas (h : InteriorFits T) (s : ℝ) (n : ℕ) :
    MeasurableSet (wins T s n) :=
  measurableSet_eq_fun (measurable_near.comp (h.measurable n)) measurable_const

theorem InteriorFits.win_probability (h : InteriorFits T) (hs : s = first ∨ s = second) :
    Tendsto (fun n => (samples n).real (wins T s n)) atTop (𝓝 (1/2)) := by
  have ht := h.marked hs (BoundedContinuousFunction.const _ 1)
  have heq (n : ℕ) :
      (∫ x, markedTest T s (BoundedContinuousFunction.const _ 1) n x ∂samples n) =
        (samples n).real (wins T s n) := by
    change (∫ x, (wins T s n).indicator (fun _ => (1:ℝ)) x ∂samples n) = _
    rw [integral_indicator_const _ (wins_meas h s n),smul_eq_mul,mul_one]
  simpa only [heq, BoundedContinuousFunction.const_apply, integral_const, probReal_univ,
    one_smul] using ht

theorem InteriorFits.eventually_cond (h : InteriorFits T) (hs : s = first ∨ s = second) :
    ∀ᶠ n : ℕ in atTop, (samples n) (wins T s n) ≠ 0 ∧
      givenWinner T s n = ProbabilityTheory.cond (samples n) (wins T s n) := by
  filter_upwards [(h.win_probability hs).eventually_const_lt (by norm_num : (0:ℝ) < 1/2)]
    with n hn
  have hp : (samples n) (wins T s n) ≠ 0 :=
    fun he => hn.ne' ((measureReal_eq_zero_iff).mpr he)
  exact ⟨hp, ite_eq_right hp⟩

/-- Conditional weak convergence of the signed cut and the two signed height errors. -/
theorem InteriorFits.conditional (h : InteriorFits T) (hs : s = first ∨ s = second) :
    TendstoInDistribution (displacement T s) atTop (fun p => tangent s (location s p))
      (givenWinner T s) law := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (measurable_displacement (h.measurable n) s).aemeasurable)
    ((continuous_tangent s).measurable.comp_aemeasurable (aemeasurable_location hs))).mpr ?_
  intro g
  have ht := (h.marked hs g).div (h.win_probability hs) (by norm_num)
  rw [show ((∫ p, g (tangent s (location s p)) ∂law) / 2) / (1/2) =
    (∫ p, g (tangent s (location s p)) ∂law) by ring] at ht
  apply ht.congr'
  filter_upwards [h.eventually_cond hs] with n hn
  change (∫ x, (wins T s n).indicator (fun x => g (displacement T s n x)) x ∂samples n) /
    (samples n).real (wins T s n) = ∫ x, g (displacement T s n x) ∂givenWinner T s n
  rw [hn.2, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_indicator (wins_meas h s n), measureReal_def, div_eq_inv_mul]

theorem InteriorFits.joint_limit (h : InteriorFits T) :
    TendstoInDistribution (joint T) atTop jointLimit samples jointLaw :=
  selector_law h.measurable (h.marked (.inl rfl)) (h.marked (.inr rfl))

end OracleCount.FixedBin
