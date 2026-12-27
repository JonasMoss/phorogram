module

public import HaarRisk.KnotCost
import Mathlib.Tactic

/-! # Tilted scores for finite menus of prunings

See oracle/notes/knot-stein.md, "Tilting the score". We use b = √a
and absorb the expected root noise into the base. The maximum may be
taken on a trimmed menu that no longer uses every coordinate. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Menu
open MeasureTheory

variable {ι : Type} (M : Menu ι)

def tiltedCost (base target b : ℝ) (z : ι → ℝ) (S : Finset ι) : ℝ :=
  M.loss base z S - b^2/2 * (M.fixed base S - target)

/-- The maximum at tilt u over s, up to common centering terms. -/
def H (s : Finset (Finset ι)) (hs : s.Nonempty) (base target b u : ℝ) (z : ι → ℝ) : ℝ :=
  s.sup' hs fun S => M.score z S - u * M.tiltedCost base target b z S

theorem score_le_H {s : Finset (Finset ι)} {hs : s.Nonempty} {S : Finset ι}
    (hS : S ∈ s) (base target b u : ℝ) (z : ι → ℝ) :
    M.score z S - u * M.tiltedCost base target b z S ≤ M.H s hs base target b u z :=
  Finset.le_sup' (fun T => M.score z T - u * M.tiltedCost base target b z T) hS

variable [Fintype ι]

private theorem integrable_score (S : Finset ι) :
    Integrable (fun z => M.score z S) (law ι) := by
  have hi (i : ι) (_ : i ∈ S) : Integrable (fun z => (M.μ i + z i)^2) (law ι) := by
    have hg : MemLp (fun z : ι → ℝ => z i) 2 (law ι) := by
      have hy : MemLp id 2 (ProbabilityTheory.gaussianReal 0 1) := by
        simpa using (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)
      exact hy.comp_measurePreserving
        (measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) i)
    exact ((memLp_const (M.μ i)).add hg).integrable_sq
  exact (integrable_finsetSum S hi).sub (integrable_const _)

theorem H_int (s : Finset (Finset ι)) (hs : s.Nonempty) (base target b u : ℝ) :
    Integrable (M.H s hs base target b u) (law ι) := by
  classical
  have hi (S : Finset ι) :
      Integrable (fun z => M.score z S - u * M.tiltedCost base target b z S) (law ι) := by
    have hl : Integrable (fun z => M.loss base z S) (law ι) :=
      (integrable_const _).add (integrable_finsetSum S
        (fun i _ => (coordinate_int i).sub (integrable_const (M.μ i ^ 2))))
    exact (M.integrable_score S).sub ((hl.sub (integrable_const _)).const_mul u)
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert S s hS ih =>
    by_cases h : s.Nonempty
    · unfold H
      simp_rw [Finset.sup'_insert h]
      exact (hi S).sup (ih h)
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      subst s
      unfold H
      simpa using hi S

end OracleCount.Knot.Menu
