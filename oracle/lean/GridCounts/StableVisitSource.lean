module
public import GridCounts.StableVisitOptMeas
public import GridCounts.StableVisitTubeMeas
public import GridCounts.StableVisitControlledMeas
public import GridCounts.StableVisitMatchWitness
import Mathlib.Tactic

/-! # Measurable path events for a shared label

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Index the full routes by integer widths. With the routes fixed, the
subsequence codes, the marks and the signed count test are deterministic.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r j m P i : ℕ} {u D K L : ℝ} {x y : ℕ → ℝ} {I : Finset ℕ}
    {f : Fin l → Fin k} {g : Fin r → Fin k}

theorem measurableSet_visitReady (u D K J H κ : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m i : ℕ) :
    MeasurableSet {p | visitReady u D 1 0 (linePath p) D K J H κ x j y m i} :=
  ((MeasurableSet.const _).inter (measurableSet_visitApart D 1 0 D x j y m i)).inter
    ((measurableSet_visitControlled u D 1 0 D J H x j y m i).inter
      (measurableSet_visitNearby D 1 0 D (κ*√u) x j y m i))

theorem measurableSet_visitCapture (u L D K J H κ n e : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) (I : Finset ℕ) :
    MeasurableSet {p | visitCapture u L D K J H κ n e (linePath p) x j y m I} := by
  have h : MeasurableSet {p | ∀ i ∈ I, visitBlock D 1 0 0 ≠ i ∧ visitBlock D 1 0 L ≠ i ∧
      visitReady u D 1 0 (linePath p) D K J H κ x j y m i} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_visitReady u D K J H κ x j y m i))
  exact (MeasurableSet.const _).inter (h.inter (MeasurableSet.const _))

def visitSource (u D K J H κ n e β σ N : ℝ) (P : ℕ)
    (a : VisitFlag k l r) (p : Path × Path) (U : Finset (Fin k)) : Prop :=
  ∃ (j m : ℕ) (f : Fin j → Fin k) (g : Fin m → Fin k),
    let x := decodeWidth u f
    let y := decodeWidth u g
    BridgeOpt k u 0 p x j ∧ BridgeOpt k u β p y m ∧
    visitCapture u (u*k) D K J H κ n e (linePath p) x j y m (visitFlagSet u D a) ∧
    visitMatch u D P x j y m a ∧ N ≤ σ*((j:ℝ)-m) ∧
    U = visitRouteMarks u x j ∪ visitRouteMarks u y m

theorem measurableSet_visitSource (u D K J H κ n e β σ N : ℝ) (P : ℕ)
    (a : VisitFlag k l r) (U : Finset (Fin k)) :
    MeasurableSet {p | visitSource u D K J H κ n e β σ N P a p U} := by
  simp only [visitSource,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun g => ?_
  exact (measurableSet_visitBridgeOpt k u 0 _ j).inter
    ((measurableSet_visitBridgeOpt k u β _ m).inter
      ((measurableSet_visitCapture u (u*k) D K J H κ n e _ j _ m _).inter (MeasurableSet.const _)))

end OracleCount.GridCone
