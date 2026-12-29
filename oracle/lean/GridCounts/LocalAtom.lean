module
public import Count.Atoms
import Mathlib.Tactic

/-! # A sharp comparison of Poisson masses

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Multiply
each mass by its rate. Shifting the count up by one turns
this into an integer times the next mass, maximized when
the rate equals this new count.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem local_atom_shift (r : ℝ≥0) (k : ℕ) :
    (r:ℝ) * (poissonMeasure r).real {k} =
      ((k+1:ℕ):ℝ) * (poissonMeasure r).real {k+1} := by
  rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
  field_simp

private theorem local_atom_mono :
    Monotone (fun k : ℕ => (k:ℝ) * (poissonMeasure (k:ℝ≥0)).real {k}) := by
  apply monotone_nat_of_le_succ
  intro k
  have hs := local_atom_shift (k:ℝ≥0) k
  rw [NNReal.coe_natCast] at hs
  refine hs.trans_le ?_
  exact mul_le_mul_of_nonneg_left (atom_peak _ (Nat.succ_pos k)) (by positivity)

theorem local_atom {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (r : ℝ≥0) (hr : (r:ℝ) ≤ n) :
    (r:ℝ) * (poissonMeasure r).real {j} ≤
      (n:ℝ) * (poissonMeasure (n:ℝ≥0)).real {n} := by
  rcases Nat.eq_or_lt_of_le hj with rfl | h
  · exact mul_le_mul hr (atom_peak r hn) measureReal_nonneg (by positivity)
  · rw [local_atom_shift]
    exact (mul_le_mul_of_nonneg_left (atom_peak r (Nat.succ_pos j)) (by positivity)).trans
      (local_atom_mono (Nat.succ_le_of_lt h))

/-- The bound extends beyond the sample size because the masses
are decreasing past the rate. -/
theorem local_atom_all {n : ℕ} (hn : 0 < n) (r : ℝ≥0) (hr : (r:ℝ) ≤ n) (j : ℕ) :
    (r:ℝ) * (poissonMeasure r).real {j} ≤
      (n:ℝ) * (poissonMeasure (n:ℝ≥0)).real {n} := by
  rcases le_total j n with h | h
  · exact local_atom hn h r hr
  induction j, h using Nat.le_induction with
  | base => exact local_atom hn le_rfl r hr
  | succ k hk ih =>
    have hle : (r:ℝ) ≤ ((k+1:ℕ):ℝ) := hr.trans (Nat.cast_le.mpr (by omega))
    exact (mul_le_mul_of_nonneg_right hle measureReal_nonneg).trans
      ((local_atom_shift r k).symm.trans_le ih)

end OracleCount.GridCone
