module
public import GridCounts.StableSlideBridge
public import GridCounts.StableSlope
import Mathlib.Tactic

/-! # The common exterior of a family of bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
All turn constraints use just the exterior. Each of the other
bins remains visible when conditioning away a single open bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {t u a A B H : ℝ} {x D : ℕ → ℝ} {j n i l : ℕ} {P : Finset ℕ}
    {W V : ℝ → ℝ} {E : Set (ℝ → ℝ)}


def visitOrigin (p : Path × Path) (z : ℝ) := linePath p z - linePath p 0

theorem measurable_visitOrigin : Measurable visitOrigin :=
  Measurable.of_eval fun _ => by unfold visitOrigin linePath; fun_prop

/-- At index i the tested interval is bin i+1. -/
def visitExteriorDomain (x : ℕ → ℝ) (P : Finset ℕ) : Set ℝ :=
  {z | 0 ≤ z ∧ ∀ i ∈ P, z ≤ x (i+1) ∨ x (i+2) ≤ z}

theorem visitExteriorDomain_anti {R : Finset ℕ} (h : R ⊆ P) :
    visitExteriorDomain x P ⊆ visitExteriorDomain x R :=
  fun _ hz => ⟨hz.1, fun i hi => hz.2 i (h hi)⟩

theorem visitExteriorDomain.trace (hx : x (i+1) < x (i+2)) (hi : i ∈ P)
    (p : Path × Path) :
    Set.EqOn (outsideTrace (x (i+1)) (x (i+2)) p) (visitOrigin p)
      (visitExteriorDomain x P) := by
  intro v hv
  rcases hv.2 i hi with h|h
  · exact outsideTrace_of_le hv.1 h _ p
  exact outsideTrace_of_ge hx h p

theorem visitExteriorDomain.knot (hx : StrictMonoOn x (Set.Iic j)) (hx₀ : x 0 = 0)
    (hp : P ⊆ range (j-1)) (hl : l ≤ j) :
    x l ∈ visitExteriorDomain x P := by
  have hm := hx.monotoneOn
  refine ⟨hx₀ ▸ hm (Nat.zero_le _) hl (Nat.zero_le l),?_⟩
  intro i hi
  have hi' := mem_range.mp (hp hi)
  rcases le_or_gt l (i+1) with h|h
  · exact .inl (hm hl (show i+1 ≤ j by omega) h)
  exact .inr (hm (show i+2 ≤ j by omega) hl h)

theorem visitExteriorDomain.other (hx : StrictMonoOn x (Set.Iic j)) (hx₀ : x 0 = 0)
    (hi : i < j-1) (hl : l < j-1) (hne : i ≠ l) :
    Set.Icc (x (l+1)) (x (l+2)) ⊆ visitExteriorDomain x {i} := by
  intro z hz
  have hm := hx.monotoneOn
  have h := hm (Nat.zero_le j) (show l+1 ≤ j by omega) (Nat.zero_le (l+1))
  rw [hx₀] at h
  refine ⟨h.trans hz.1,?_⟩
  intro v hv
  rw [mem_singleton.mp hv]
  rcases lt_or_gt_of_ne hne with hi'|hi'
  · exact .inr ((hm (show i+2 ≤ j by omega) (show l+1 ≤ j by omega) (by omega)).trans hz.1)
  exact .inl (hz.2.trans (hm (show l+2 ≤ j by omega) (show i+1 ≤ j by omega) (by omega)))

def visitTurns (x D : ℕ → ℝ) (j : ℕ) : Set (ℝ → ℝ) :=
  {W | ∀ i < j-1, |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ D i}

theorem measurableSet_visitTurns (x D : ℕ → ℝ) (j : ℕ) :
    MeasurableSet (visitTurns x D j) := by
  unfold visitTurns
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.imp (MeasurableSet.const _) ?_
  unfold edgeTurn edgeSlope
  exact measurableSet_le (by fun_prop) measurable_const

theorem visitTurns.origin (p : Path × Path) :
    visitOrigin p ∈ visitTurns x D j ↔ linePath p ∈ visitTurns x D j := by
  simp only [visitTurns,Set.mem_ofPred_eq,edgeTurn,edgeSlope,visitOrigin,sub_sub_sub_cancel_right]

theorem visitTurns.congr (hx : StrictMonoOn x (Set.Iic j)) (hx₀ : x 0 = 0)
    (hp : P ⊆ range (j-1)) (h : Set.EqOn W V (visitExteriorDomain x P)) :
    W ∈ visitTurns x D j ↔ V ∈ visitTurns x D j := by
  have he (l) (hl : l ≤ j) : W (x l) = V (x l) :=
    h (visitExteriorDomain.knot hx hx₀ hp hl)
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  unfold edgeTurn edgeSlope
  rw [he i (by omega),he (i+1) (by omega),he (i+2) (by omega)]

end OracleCount.GridCone
