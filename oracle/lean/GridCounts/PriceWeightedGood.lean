module
public import GridCounts.LLNFlags
import Mathlib.Tactic

/-! # Simultaneous estimates at the two comparison prices

For oracle/notes/ratio-one-general.md §5, Steps 3b and 4. The same
flags apply to both prices. Only the unflagged windows require the
cost comparison. On flagged windows retain every possible sample fit.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.CountExperiment

/-- Estimates for a single outcome on the common experiment. The sample
fit is counted in bins, using the left endpoint as lattice offset. -/
structure PriceGood {f : ℝ → ℝ} {n : ℕ} {G R C A : ℝ}
    {ι : Type} [Fintype ι] {w : ι → CountWindow (cubeTime n) (G/cubeTime n) R}
    (a : CountExperiment f n C A w) (D H ω h τ ε : ℝ)
    (E : ι → Set ((Fin n → ℝ) × (∀ j, (w j).Path)))
    (g : (Fin n → ℝ) → ℝ → ℝ) (S : ι → (Fin n → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (∀ j, (w j).Path)) : Prop where
  control : ∀ i, z ∉ E i → PriceControl f G R D h H ω τ (w i) z.1 (z.2 i)
  slopes : ∀ i, let q := stepLine f (w i).x (S i z.1)
    BoundedSlope (w i).l (w i).r D (g z.1) ∧ BoundedSlope (w i).l (w i).r D q ∧
      BoundedSlope (w i).l (w i).r ω (g z.1-q)
  fits : ∀ k : ι → ℕ, (∀ i, z ∈ E i → ∃ t : ℕ → ℝ,
    BestPath (latticeSites (w i).l (1/G))
      (histogramFee (leftCDF z.1) (g z.1) (samplePrice n (cubeTime n) G 0)) t (k i) ∧
    t 0 = (w i).l ∧ t (k i) = (w i).r) →
    (∑ i, (E i).indicator (fun _ => (k i:ℝ)/(G/cubeTime n)^((1:ℝ)/5)) z) ≤ ε*cubeTime n
  gaussian : ∀ β ∈ ({h,-h} : Set ℝ),
    (∑ i, (E i).indicator (fun u => (w i).count f β (u.2 i,S i u.1)) z) ≤ ε*cubeTime n
  centered : ∀ β ∈ ({h,-h} : Set ℝ),
    |∑ i, a.fluctuation S (fun _ => β) i z| ≤ ε*cubeTime n

end OracleCount.GridCone.CountExperiment
