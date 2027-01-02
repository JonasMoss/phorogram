module
public import GridCounts.StableVisitTransfer
import Mathlib.Tactic

/-! # Transferring Gaussian events with bounded overlap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each choice of anchors may use a different change of variables.
Count the possible anchor choices at the destination to bound the
sum of their probabilities.
-/

open Real MeasureTheory Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type*} [Fintype ι]

theorem visit_sum_multiplicity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {B : ι → Set Ω} {M : ℝ} (hB : ∀ i, MeasurableSet (B i))
    (hmult : ∀ v, ((univ.filter fun i => v ∈ B i).card:ℝ) ≤ M) :
    ∑ i, μ.real (B i) ≤ M * μ.real (⋃ i, B i) := by
  let f (i : ι) := (B i).indicator (fun _ => (1:ℝ))
  have hi (i) (_ : i ∈ (univ : Finset ι)) : Integrable (f i) μ :=
    (integrable_const _).indicator (hB i)
  have hU := MeasurableSet.iUnion hB
  have hp (v : Ω) : ∑ i, f i v ≤ (⋃ i, B i).indicator (fun _ => M) v := by
    by_cases hv : v ∈ ⋃ i, B i
    · rw [Set.indicator_of_mem hv]
      simp only [f,Set.indicator,sum_boole]
      exact hmult v
    rw [Set.indicator_of_notMem hv]
    exact le_of_eq (sum_eq_zero fun i _ =>
      Set.indicator_of_notMem (fun h => hv (Set.mem_iUnion.mpr ⟨i,h⟩)) _)
  have h := integral_mono (integrable_finsetSum _ hi) ((integrable_const _).indicator hU) hp
  rw [integral_finsetSum _ hi,integral_indicator_const _ hU,smul_eq_mul,mul_comm] at h
  exact (sum_congr rfl fun i _ => (integral_indicator_one (μ:=μ) (hB i)).symm).trans_le h

theorem visit_transfer_multiplicity {k : ℕ} {u δ M : ℝ}
    {F : ι → (Fin k → ℝ) → (Fin k → ℝ)} {A B : ι → Set (Fin k → ℝ)}
    (hu : 0 < u) (hf : ∀ i, MeasurePreserving (F i) volume volume)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hm : ∀ i, Set.MapsTo (F i) (A i) (B i))
    (hd : ∀ i, ∀ v ∈ A i, normalDensity 0 (fun _ => u.toNNReal) v ≤
      exp δ * normalDensity 0 (fun _ => u.toNNReal) (F i v))
    (hmult : ∀ v, ((univ.filter fun i => v ∈ B i).card:ℝ) ≤ M) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ i, A i) ≤ exp δ * M * μ.real (⋃ i, B i) := by
  intro μ
  refine (measureReal_iUnion_fintype_le A).trans ((sum_le_sum fun i _ =>
    visit_transfer hu (hf i) (hA i) (hB i) (hm i) (hd i)).trans ?_)
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (visit_sum_multiplicity μ hB hmult) (exp_pos δ).le

end OracleCount.GridCone
