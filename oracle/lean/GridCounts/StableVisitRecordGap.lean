module
public import GridCounts.StableVisitRecordCount
public import GridCounts.StableVisitBias
import Mathlib.Tactic

/-! # A one-sided test for a count discrepancy

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For each group read the least optimal count at one price. Only the
record on the side with a proposed surplus needs a bound on how
much the count could fall as the endpoints and the price change.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι : Type*} [Fintype ι] {k : ℕ} {u D w : ℝ} {T : VisitScheme k}
    {U : ι → Set (Fin k)} {v : Fin k → ℝ} {Q : ι → (Fin k → ℝ) → VisitEnds k}

def VisitScheme.countScore (u w : ℝ) (P : (Fin k → ℝ) → VisitEnds k)
    (z : Fin k → ℝ) (r : Fin k → Option ℝ) : ℝ := visitRecordMin u w (P z) r

/-- Each pair of sections can have its own endpoints and prices.
No selection of measurable optimizers is part of the hypothesis. -/
def visitSection (u w : ℝ) (P : VisitEnds k) (r : Fin k → Option ℝ) (j : ℕ) : Prop :=
  ∃ x : ℕ → ℝ, ∃ p ≤ w, P r (x 0) (x j) ∧
    BestPath (visitRecordSites u r) (fee (visitRecordHeight u r) id p) x j

theorem visitSection.bounds {P : VisitEnds k} {r : Fin k → Option ℝ} {j : ℕ}
    (h : visitSection u w P r j) :
    visitRecordMin u w P r ∈ visitRecordBins u w P r ∧ visitRecordMin u w P r ≤ j := by
  obtain ⟨x,p,hp,he,ox⟩ := h
  exact ox.visit_record_min he hp

theorem visit_count_score {b V η : ℝ} {X Y : ι → ℕ}
    (hx : ∀ i, visitSection u w (Q i (T.exterior v))
      (fun n => (T.record D (U i) v n).1) (X i))
    (hy : ∀ i, visitSection u w (Q i (T.exterior v))
      (fun n => (T.record D (U i) v n).2) (Y i))
    (hg : b + η ≤ ∑ i, ((X i:ℝ) - Y i))
    (hc : (∑ i, ((X i:ℝ) + Y i)^2) ≤ V)
    (ha : ∀ Z : ι → ℕ, (∀ i, Z i ∈ visitRecordBins u w (Q i (T.exterior v))
      (fun n => (T.record D (U i) v n).1) ∧ Z i ≤ X i) →
      (∑ i, ((X i:ℝ) - Z i)) ≤ η) :
    let G := fun i => T.scoreGap D (U i) (VisitScheme.countScore u w (Q i)) v
    b ≤ ∑ i, G i ∧ (∑ i, (G i)^2) ≤ V := by
  let A := fun i => visitRecordMin u w (Q i (T.exterior v))
    (fun n => (T.record D (U i) v n).1)
  let B := fun i => visitRecordMin u w (Q i (T.exterior v))
    (fun n => (T.record D (U i) v n).2)
  have hA (i) : (A i:ℝ) ≤ X i := Nat.cast_le.mpr (hx i).bounds.2
  have hB (i) : (B i:ℝ) ≤ Y i := Nat.cast_le.mpr (hy i).bounds.2
  change b ≤ ∑ i, ((A i:ℝ) - B i) ∧ (∑ i, ((A i:ℝ) - B i)^2) ≤ V
  constructor
  · have he := ha A (fun i => (hx i).bounds)
    have hf : ∑ i, (B i:ℝ) ≤ ∑ i, (Y i:ℝ) := sum_le_sum (fun i _ => hB i)
    simp only [sum_sub_distrib] at hg he ⊢
    linarith only [hg,he,hf]
  refine le_trans (sum_le_sum fun i _ => ?_) hc
  apply sq_le_sq'
  · linarith only [hB i,Nat.cast_nonneg (α:=ℝ) (A i),Nat.cast_nonneg (α:=ℝ) (X i)]
  linarith only [hA i,Nat.cast_nonneg (α:=ℝ) (B i),Nat.cast_nonneg (α:=ℝ) (Y i)]

end OracleCount.GridCone
