module
public import GridCounts.RatioTransfer
public import GridCounts.LLNLimsup
public import GridCounts.GMomentReflected
public import GridCounts.CostVisit
import Mathlib.Tactic

/-! # Common reference counts for the two window problems

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 1.
A window with m knots contributes m-1 bins. Its reference value is
the zero-price Gaussian first moment at the population slope.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

def CountWindow.reference {T Λ R : ℝ} (v : CountWindow T Λ R) (f : ℝ → ℝ) : ℝ :=
  binMoment (latticeLaw v.k f v.x Λ) Λ (deriv f v.x) 0 1

def WindowAccurate (f : ℝ → ℝ) {n : ℕ} (G : ℝ) {R : ℝ} {ι : Type} [Fintype ι]
    (w : ι → CountWindow (cubeTime n) (G/cubeTime n) R) (q : ℝ → ℝ) (ε : ℝ)
    (X : Fin n → ℝ) : Prop :=
  ∀ m : ι → ℕ, (∀ i, m i ∈ optimalCounts (latticeSites 0 (1/G))
      (windowFee X (cubeTime n) G q 0) (w i).l (w i).r) →
    |(G/cubeTime n)^(-(1:ℝ)/5) * ((∑ i, (m i:ℝ)) - (Fintype.card ι:ℝ)) -
      ∑ i, (w i).reference f| ≤ ε * cubeTime n

open GeneralPilot

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ} {G R ε η C A : ℝ}
  {ι : Type} [Fintype ι] {w : ι → CountWindow (cubeTime n) (G/cubeTime n) R}
  (a : CountExperiment f n C A w) {g : (Fin n → ℝ) → ℝ → ℝ}
  {S : ι → (Fin n → ℝ) → ℝ}

omit [IsProbabilityMeasure (densLaw f)] [Fintype ι] in
theorem CountExperiment.mean_error (hf : H1Density f) (i : ι)
    (z : (Fin n → ℝ) × (∀ i, (w i).Path))
    (hmean : WindowMeans f (cubeTime n) (G/cubeTime n) (w i).x R (S i z.1) 0 ε) :
    |(w i).count f 0 (z.2 i,S i z.1) - a.fluctuation S (fun _ => 0) i z -
      (w i).reference f| ≤ ε := by
  have hs := (hmean (w i).pos (le_refl 0) (by norm_num)
    (inferInstance : IsProbabilityMeasure (a.J i).snd) (a.strong i).gaussian (w i).grid).1
  rw [WindowGaussian.drift_law (a.strong i).gaussian hf (w i).grid] at hs
  rw [a.fluctuation_eq hf]
  simpa only [zero_mul,sub_sub_cancel,CountWindow.reference] using hs

theorem CountExperiment.gap_tail (ht : 0 < cubeTime n) (hε : 0 < ε) (hη : 0 < η)
    (hc : Fintype.card ι ≤ cubeTime n)
    (hgap : ∀ i, WindowGapBound f n G (w i).l (w i).r (w i).x (ε*η) g (S i) (a.J i)) :
    a.law.real {z | ε*cubeTime n < ∑ i,
      windowGap f n G (w i).l (w i).r (w i).x g (S i) (z.1,z.2 i)} ≤ η := by
  refine ratio_markov (P := a.law) (ι := ι) (F := fun i z =>
    windowGap f n G (w i).l (w i).r (w i).x g (S i) (z.1,z.2 i)) ht hε hη hc ?_ ?_ ?_
  · exact fun i => (a.window i).integrable_comp_of_integrable (hgap i).1
  · intro i z
    obtain ⟨hs,hl,hr⟩ := (w i).grid.endpoints
    exact mul_nonneg (rpow_pos_of_pos (w i).grid.mesh _).le
      (countGap_nonneg hs hl hr ((w i).grid.length_bound (w i).pos).1 _ _)
  · intro i
    obtain ⟨hi,hb⟩ := hgap i
    rw [← (a.window i).map_eq] at hi hb
    rwa [integral_map (a.window i).aemeasurable hi.aestronglyMeasurable] at hb

end OracleCount.GridCone
