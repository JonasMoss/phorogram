module

public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! # The least of A_i² + g_i over a finite set -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

variable {ι : Type*} {D : Finset ι}

/-- The least of A_i² + g_i. -/
def least (D : Finset ι) (hD : D.Nonempty) (A g : ι → ℝ) : ℝ := D.inf' hD fun i => A i^2 + g i

theorem least_continuous {γ : Type*} [TopologicalSpace γ] (hD : D.Nonempty) {A g : γ → ι → ℝ}
    (hA : ∀ i, Continuous fun p => A p i) (hg : ∀ i, Continuous fun p => g p i) :
    Continuous fun p => least D hD (A p) (g p) :=
  Continuous.finset_inf'_apply hD fun i _ => ((hA i).pow 2).add (hg i)

theorem least_measurable {γ : Type*} [MeasurableSpace γ] (hD : D.Nonempty) {A g : γ → ι → ℝ}
    (hA : ∀ i, Measurable fun p => A p i) (hg : ∀ i, Measurable fun p => g p i) :
    Measurable fun p => least D hD (A p) (g p) := by
  have hf (i : ι) : Measurable fun p => A p i^2 + g p i := ((hA i).pow_const 2).add (hg i)
  unfold least
  induction hD using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i
  | cons i s h hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf i).min ih

theorem least_nonneg (hD : D.Nonempty) {A g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) : 0 ≤ least D hD A g :=
  (Finset.le_inf'_iff _ _).2 fun i _ => add_nonneg (sq_nonneg _) (hg i)

end OracleCount.BrownianRange
