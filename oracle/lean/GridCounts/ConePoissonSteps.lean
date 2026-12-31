module

public import GridCounts.ConePoisson
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # Unit Poisson increments for the functional central limit theorem

For oracle/notes/ratio-one-general.md, §3, Lemma 1. In integrated-intensity
time, each unit interval contributes an independent Poisson count of mean
one. Applying the Poisson shift identity twice gives the two moments needed
for the interpolated walk.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Centered counts have finite second moment and variance equal to their rate. -/
theorem poisson_centered_moments (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n:ℝ)-r) 2 (poissonMeasure r) ∧
    (∫ n, (n:ℝ)-r ∂poissonMeasure r) = 0 ∧
    Var[fun n : ℕ => (n:ℝ)-r; poissonMeasure r] = r := by
  have h₁ := poisson_shift r (fun _ => 1) (integrable_const 1)
  simp only [mul_one,integral_const,probReal_univ,one_smul] at h₁
  have h₂ := poisson_shift r (fun n => (n:ℝ)) (by
    simp only [Nat.cast_add,Nat.cast_one]
    exact h₁.1.add (integrable_const (1:ℝ)))
  simp only [Nat.cast_add,Nat.cast_one,integral_add h₁.1 (integrable_const (1:ℝ)),
    h₁.2,integral_const,probReal_univ,one_smul,← sq] at h₂
  have hm : MemLp (fun n : ℕ => (n:ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq h₁.1.aestronglyMeasurable).mpr h₂.1
  refine ⟨hm.sub (memLp_const (r:ℝ)), ?_, ?_⟩
  · rw [integral_sub h₁.1 (integrable_const _), h₁.2, integral_const,probReal_univ,
      one_smul,sub_self]
  · rw [variance_sub_const h₁.1.aestronglyMeasurable, variance_eq_sub hm]
    simp only [Pi.pow_apply,h₂.2,h₁.2]
    ring

/-- Canonical independent counts on unit intervals. -/
def poissonStepsLaw : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ => poissonMeasure 1

instance : IsProbabilityMeasure poissonStepsLaw := by
  unfold poissonStepsLaw
  infer_instance

theorem poissonStepsLaw_indep : iIndepFun (fun i (ω : ℕ → ℕ) => ω i) poissonStepsLaw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => poissonMeasure 1)
    (X := fun _ => id) (fun _ => measurable_id)

theorem poissonStepsLaw_eval (i : ℕ) :
    HasLaw (fun ω => ω i) (poissonMeasure 1) poissonStepsLaw :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => poissonMeasure 1) i).hasLaw

def poissonStep (k : ℕ) (ω : ℕ → ℕ) : ℝ := (ω k:ℝ)-1

/-- All the step hypotheses of Donsker's theorem in the unit-variance case. -/
theorem poissonStep_facts :
    iIndepFun poissonStep poissonStepsLaw ∧
    (∀ k, IdentDistrib (poissonStep k) (poissonStep 0) poissonStepsLaw poissonStepsLaw) ∧
    MemLp (poissonStep 0) 2 poissonStepsLaw ∧
    (∫ ω, poissonStep 0 ω ∂poissonStepsLaw) = 0 ∧
    Var[poissonStep 0; poissonStepsLaw] = 1 := by
  let f := fun n : ℕ => (n:ℝ)-1
  have hf : Measurable f := Measurable.of_discrete
  have hm : MemLp f 2 (poissonMeasure 1) ∧
      (∫ n, f n ∂poissonMeasure 1) = 0 ∧ Var[f; poissonMeasure 1] = 1 := by
    simpa only [NNReal.coe_one] using poisson_centered_moments 1
  have he := poissonStepsLaw_eval 0
  refine ⟨poissonStepsLaw_indep.comp (fun _ => f) (fun _ => hf), ?_,
    he.memLp_comp hm.1, (he.integral_comp hf.aestronglyMeasurable).trans hm.2.1, ?_⟩
  · exact fun k => ((poissonMeasure 1).identDistrib_eval_infinitePi k 0).comp hf
  · have h := measurePreserving_eval_infinitePi (fun _ : ℕ => poissonMeasure 1) 0
    exact (h.variance_fun_comp hf.aemeasurable).trans hm.2.2

end OracleCount.GridCone
