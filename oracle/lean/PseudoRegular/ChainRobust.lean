module

public import PseudoRegular.ChainRows
public import PseudoRegular.BrownianWindow
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
variable {k : ℕ}

/-- Independent windows for the vertices and intervening midpoints. -/
abbrev ChainPaths (k : ℕ) := ChainRow k → C(unitInterval, ℝ)

def midpointTimes (u : ChainRow k → I) : Prop :=
  ∀ j : Fin k, 2 * (u (.inr j)).val =
    (u (.inl j.castSucc)).val + (u (.inl j.succ)).val

def centralTimes (k : ℕ) : Set (ChainRow k → I) :=
  {u | midpointTimes u ∧ ∀ i, |(u i).val - 1/2| ≤ 1/8}

theorem central_closed : IsClosed (centralTimes k) := by
  unfold centralTimes midpointTimes
  simp only [ofPred_and,ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)

/-- The child induction controls a smaller Lipschitz bound than amplitude. -/
def permittedShift (b L : ℝ) (v : ChainPaths k) : Prop :=
  ∀ i, (∀ u, |v i u| ≤ b) ∧
    (∀ u w : I, |v i u - v i w| ≤ L * |u.val-w.val|)

/-- The windows contain an approximate chain for every allowed perturbation. -/
def chainRobust (k : ℕ) (b L ε : ℝ) : Set (ChainPaths k) :=
  {X | ∀ v : ChainPaths k, permittedShift b L v →
    ∃ u ∈ centralTimes k, ∀ i, |X i (u i) - v i (u i)| ≤ ε}

variable {b L ε : ℝ}

theorem chainRobust_closed : IsClosed (chainRobust k b L ε) := by
  unfold chainRobust
  rw [ofPred_forall]
  refine isClosed_iInter fun v => ?_
  by_cases hv : permittedShift b L v
  · let S := {p : ChainPaths k × (ChainRow k → I) | p.2 ∈ centralTimes k ∧
      ∀ i, |p.1 i (p.2 i) - v i (p.2 i)| ≤ ε}
    have hs : IsClosed S := by
      simp only [S,ofPred_and,ofPred_forall]
      exact (central_closed.preimage continuous_snd).inter
        (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
    convert isClosedMap_fst_of_compactSpace S hs using 1
    ext x
    simp [S,hv,mem_image]
  simp [hv]

theorem chainRobust_mono {δ : ℝ} (h : ε ≤ δ) :
    chainRobust k b L ε ⊆ chainRobust k b L δ := by
  intro X hx v hv
  obtain ⟨u,hu,he⟩ := hx v hv
  exact ⟨u,hu,fun i => (he i).trans h⟩

theorem chainRobust_exact {e : ℕ → ℝ} (ha : Antitone e) (he : Tendsto e atTop (nhds 0)) :
    (⋂ j, chainRobust k b L (e j)) = chainRobust k b L 0 := by
  refine Subset.antisymm ?_ (subset_iInter fun j => chainRobust_mono (ha.le_of_tendsto he j))
  intro X hx v hv
  let S := fun j => {u ∈ centralTimes k | ∀ i, |X i (u i) - v i (u i)| ≤ e j}
  have hs (j) : IsClosed (S j) := by
    simp only [S,ofPred_and,ofPred_forall]
    exact central_closed.inter (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun j _ h => ⟨h.1,fun i => (h.2 i).trans (ha (Nat.le_succ j))⟩)
    (fun j => mem_iInter.mp hx j v hv) (hs 0).isCompact hs
  exact ⟨u,(mem_iInter.mp hu 0).1, fun i => ge_of_tendsto' he fun j => (mem_iInter.mp hu j).2 i⟩

theorem chainRobust_prob {e : ℕ → ℝ} (ha : Antitone e) (he : Tendsto e atTop (nhds 0))
    {P : Measure (ChainPaths k)} [IsFiniteMeasure P] {p : ℝ≥0∞}
    (hp : ∀ j, p ≤ P (chainRobust k b L (e j))) :
    p ≤ P (chainRobust k b L 0) := by
  rw [← chainRobust_exact ha he]
  exact ge_of_tendsto' (tendsto_measure_iInter_atTop
    (fun j => chainRobust_closed.measurableSet.nullMeasurableSet)
    (fun _ _ h => chainRobust_mono (ha h)) ⟨0,measure_ne_top _ _⟩) hp

end OracleCount.PseudoRegular
