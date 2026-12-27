module

public import FixedBin.Conditional
public import FixedBin.Limit
public import FixedBin.WidthFit
public import FixedBin.WidthRates
import Mathlib.Tactic

/-! # One increasing polynomial density with two different rates

The least-squares example of oracle/note/fixed-bin/README.md, “An explicit
degree-six density”. The strict-left empirical CDF counts an observation at
the cut in the right bin. The two heights are fitted, and errors are taken
relative to the nearest population maximizer. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- The two interior ties are the only maximizers even allowing collapsed bins. -/
theorem population_maxima {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    M t ≤ 65/64 ∧ (M t = 65/64 ↔ t = 1/2 ∨ t = 11/20) := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    norm_num [M,score]
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    norm_num [M,score]
  exact ⟨score_le h h', score_eq_iff h h'⟩

/-- A fair coin determines the limiting cut and both log exponents. -/
def limitTriple (b : Bool) : ℝ × ℝ≥0∞ × ℝ≥0∞ :=
  if b then (1/2,1/7,1/7) else (11/20,1/3,1/3)

/-- For every admissible sequence of minimum widths and every measurable
1/n-optimal sequence of fits, we have the joint limit and no deterministic
two-sided normalization for either error. -/
theorem two_rates {w : ℕ → ℝ} (hw : Widths w) {U : Sequence} (h : FitsWidths w U) :
    TendstoInDistribution (report U) atTop limitTriple samples
      (bernoulliMeasure true false ⟨1/2,by norm_num⟩) ∧
    ∀ b : ℕ → ℝ, ¬ TwoSided samples (cutLoss U) b ∧ ¬ TwoSided samples (heightLoss U) b := by
  have hl : limitTriple = fun b : Bool => if b then atom first else atom second := by
    funext b
    cases b <;> norm_num [atom, rho, first, second, limitTriple, ENNReal.ofReal_div_of_pos]
  rw [hl]
  exact ⟨(h.sharp hw).log_limit, (h.sharp hw).no_deterministic_rate⟩

/-- An unconditional example, with the least width n^(-1/4)/2.
The sequence is chosen before the deterministic normalizer. -/
theorem counterexample :
    H1Density f ∧ (∀ t ∈ Icc (0:ℝ) 1, 0 < f t) ∧ StrictMonoOn f (Icc (0:ℝ) 1) ∧
    (∃ p : Polynomial ℝ, p.natDegree = 6 ∧ ∀ t : ℝ, p.eval t = f t) ∧
    ∃ U : Sequence, FitsWidths exampleWidth U ∧
      TendstoInDistribution (report U) atTop limitTriple samples
        (bernoulliMeasure true false ⟨1/2,by norm_num⟩) ∧
      ∀ b : ℕ → ℝ, ¬ TwoSided samples (cutLoss U) b ∧ ¬ TwoSided samples (heightLoss U) b := by
  obtain ⟨U,hU⟩ := exists_fitsWidths exampleWidth_spec
  exact ⟨h1, f_pos, f_strictMonoOn, f_degree_six, U, hU, two_rates exampleWidth_spec hU⟩

open HistogramAIC.Linear (law)

/-- The selector and all three signed errors have a joint weak limit.
At either winning cut the conditional law is the tangent image of a
two-sided Brownian maximizer in probability time. -/
theorem argmax_laws {w : ℕ → ℝ} (hw : Widths w) {T : Sequence} (h : FitsWidths w T) :
    TendstoInDistribution (joint T) atTop jointLimit samples jointLaw ∧
    ∀ s, s = first ∨ s = second →
      TendstoInDistribution (displacement T s) atTop (fun p => tangent s (location s p))
        (givenWinner T s) law :=
  ⟨(h.interiorFits hw).joint_limit, fun _ hs => (h.interiorFits hw).conditional hs⟩

/-- The same two laws on the fixed search interval [1/10, 9/10]. -/
theorem fixed_argmax_laws {T : Sequence} (h : FitsAll T) :
    TendstoInDistribution (joint T) atTop jointLimit samples jointLaw ∧
    ∀ s, s = first ∨ s = second →
      TendstoInDistribution (displacement T s) atTop (fun p => tangent s (location s p))
        (givenWinner T s) law :=
  ⟨h.interiorFits.joint_limit, fun _ hs => h.interiorFits.conditional hs⟩

/-- An admissible sequence of fits with a shrinking least width and the joint limit. -/
theorem argmax_example :
    ∃ T : Sequence, FitsWidths exampleWidth T ∧
      TendstoInDistribution (joint T) atTop jointLimit samples jointLaw := by
  obtain ⟨T,h⟩ := exists_fitsWidths exampleWidth_spec
  exact ⟨T,h,(argmax_laws exampleWidth_spec h).1⟩

end OracleCount.FixedBin
