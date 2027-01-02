module
public import GridCounts.StableVisitOppositeMarks
public import GridCounts.StableVisitSourceExists
import Mathlib.Tactic

/-! # Source events with the translated contacts marked

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the same two routes and label as in the original source event.
For fixed routes, test the enlarged mark set one lattice time at a time.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r : ℕ} [NeZero k] {u : ℝ}

def visitExtraSource (hu : 0 < u) (H' : ℝ) (N' : ℕ) (D K J H κ n e β σ N : ℝ) (P : ℕ)
    (a : VisitFlag k l r) (p : Path × Path) (U : Finset (Fin k)) : Prop :=
  ∃ (j m : ℕ) (f : Fin j → Fin k) (g : Fin m → Fin k),
    let x := decodeWidth u f
    let y := decodeWidth u g
    BridgeOpt k u 0 p x j ∧ BridgeOpt k u β p y m ∧
    visitCapture u (u*k) D K J H κ n e (linePath p) x j y m (visitFlagSet u D a) ∧
    visitMatch u D P x j y m a ∧ N ≤ σ*((j:ℝ)-m) ∧
    U = (visitRouteMarks u x j ∪ visitRouteMarks u y m) ∪
      visitOppositeMarks hu D H' N' a y m (visitOrigin p)

private theorem measurableSet_visitExtraMarks (hu : 0 < u) (D H' : ℝ) (N' : ℕ)
    (a : VisitFlag k l r) (y : ℕ → ℝ) (m : ℕ) (U V : Finset (Fin k)) :
    MeasurableSet {p | U = V ∪ visitOppositeMarks hu D H' N' a y m (visitOrigin p)} := by
  simp only [Finset.ext_iff,Set.ofPred_forall,mem_union]
  refine MeasurableSet.iInter fun i => MeasurableSet.iff (MeasurableSet.const _) ?_
  exact (MeasurableSet.const _).union
    ((measurableSet_visitOppositeMarks hu D H' N' a y m i).preimage measurable_visitOrigin)

theorem measurableSet_visitExtraSource (hu : 0 < u) (H' : ℝ) (N' : ℕ)
    (D K J H κ n e β σ N : ℝ) (P : ℕ) (a : VisitFlag k l r) (U : Finset (Fin k)) :
    MeasurableSet {p | visitExtraSource hu H' N' D K J H κ n e β σ N P a p U} := by
  simp only [visitExtraSource,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun g => ?_
  exact (measurableSet_visitBridgeOpt k u 0 _ j).inter
    ((measurableSet_visitBridgeOpt k u β _ m).inter
      ((measurableSet_visitCapture u (u*k) D K J H κ n e _ j _ m _).inter
        ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
          (measurableSet_visitExtraMarks hu D H' N' a (decodeWidth u g) m U _)))))

theorem visitSource.extra {D K J H κ n e β σ N : ℝ} {P : ℕ}
    {a : VisitFlag k l r} {p : Path × Path} {U : Finset (Fin k)}
    (h : visitSource u D K J H κ n e β σ N P a p U) (hu : 0 < u) (H' : ℝ) (N' : ℕ) :
    ∃ U', visitExtraSource hu H' N' D K J H κ n e β σ N P a p U' := by
  obtain ⟨j,m,f,g,hx,hy,hc,hm,hgap,_⟩ := h
  exact ⟨_,j,m,f,g,hx,hy,hc,hm,hgap,rfl⟩

end OracleCount.GridCone
