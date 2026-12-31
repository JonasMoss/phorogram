module
public import GridCounts.LocalRecord
import Mathlib.Tactic

/-! # Replacing observations outside a window

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Keep observations
in A and fill the other coordinates from the conditional law on Aᶜ.
The fill sample may be drawn independently of the original data.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def outsideLaw (P : Measure ℝ) (A : Set ℝ) := (P Aᶜ)⁻¹ • P.restrict Aᶜ

def splice (A : Set ℝ) {n : ℕ} (X Y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if X i ∈ A then X i else Y i

theorem measurable_splice {A : Set ℝ} (ha : MeasurableSet A) (n : ℕ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => splice A z.1 z.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hm : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 i) := by fun_prop
  exact Measurable.ite (hm ha) hm (by fun_prop)

variable (P : Measure ℝ) [IsProbabilityMeasure P] {A : Set ℝ}

theorem outside_ne_zero (ha : MeasurableSet A) (hp : P.real A < 1) : P Aᶜ ≠ 0 := by
  have h : 0 < P.real Aᶜ := by
    rw [measureReal_compl ha,probReal_univ]
    exact sub_pos.mpr hp
  exact (ENNReal.toReal_pos_iff.mp h).1.ne'

theorem outside_probability (ha : MeasurableSet A) (hp : P.real A < 1) :
    IsProbabilityMeasure (outsideLaw P A) := by
  constructor
  rw [outsideLaw,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (outside_ne_zero P ha hp) (measure_ne_top _ _)

omit [IsProbabilityMeasure P] in
theorem outside_ae (ha : MeasurableSet A) : ∀ᵐ x ∂outsideLaw P A, x ∉ A :=
  Measure.ae_smul_measure (ae_restrict_mem ha.compl) _

end OracleCount.GridCone
