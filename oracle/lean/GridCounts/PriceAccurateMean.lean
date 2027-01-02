module
public import GridCounts.RatioLocal
import Mathlib.Tactic

/-! # Comparing the centred counts to the two reference prices

For oracle/notes/ratio-one-general.md §5, (5.3) and the conclusions
of Theorems 2 and 3. The lower bound uses a positive price, the
upper bound a negative price. The reference uses the population slope
and doubles the magnitude of the price.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def CountWindow.priceReference {T Λ R : ℝ} (w : CountWindow T Λ R) (f : ℝ → ℝ) (β : ℝ) : ℝ :=
  binMoment (latticeLaw w.k f w.x Λ) Λ (deriv f w.x) (β*Λ^(-(6:ℝ)/5)) 1

def PriceAccurate (f : ℝ → ℝ) {n : ℕ} (G : ℝ) {R : ℝ} {ι : Type} [Fintype ι]
    (w : ι → CountWindow (cubeTime n) (G/cubeTime n) R) (q : ℝ → ℝ) (h ε : ℝ)
    (X : Fin n → ℝ) : Prop :=
  ∀ m : ι → ℕ, (∀ i, m i ∈ optimalCounts (latticeSites 0 (1/G))
      (windowFee X (cubeTime n) G q 0) (w i).l (w i).r) →
    (∑ i, (w i).priceReference f (2*h)) - ε*cubeTime n ≤
      (G/cubeTime n)^(-(1:ℝ)/5) * ((∑ i, (m i:ℝ)) - (Fintype.card ι:ℝ)) ∧
    (G/cubeTime n)^(-(1:ℝ)/5) * ((∑ i, (m i:ℝ)) - (Fintype.card ι:ℝ)) ≤
      (∑ i, (w i).priceReference f (-2*h)) + ε*cubeTime n

variable {f : ℝ → ℝ} {n : ℕ} {G R C A h ε : ℝ} {ι : Type}
  {w : ι → CountWindow (cubeTime n) (G/cubeTime n) R}
  (a : CountExperiment f n C A w) {S : ι → (Fin n → ℝ) → ℝ}

theorem CountExperiment.price_mean_bounds (hf : H1Density f) (hh : 0 ≤ h)
    (i : ι) (z : (Fin n → ℝ) × (∀ j, (w j).Path))
    (hm : WindowMeans f (cubeTime n) (G/cubeTime n) (w i).x R (S i z.1) (2*h) ε) :
    (w i).priceReference f (2*h) ≤
      (w i).count f h (z.2 i,S i z.1) - a.fluctuation S (fun _ => h) i z + ε ∧
    (w i).count f (-h) (z.2 i,S i z.1) - a.fluctuation S (fun _ => -h) i z ≤
      (w i).priceReference f (-2*h) + ε := by
  have hs := (hm (w i).pos hh le_rfl (inferInstance : IsProbabilityMeasure (a.J i).snd)
    (a.strong i).gaussian (w i).grid).2
  rw [WindowGaussian.drift_law (a.strong i).gaussian hf (w i).grid] at hs
  rw [a.fluctuation_eq hf,a.fluctuation_eq hf]
  simpa only [sub_sub_cancel,CountWindow.priceReference,mul_assoc,neg_mul] using And.symm hs

end OracleCount.GridCone
