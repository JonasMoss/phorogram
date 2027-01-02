module
public import GridCounts.PriceAccurateMean
public import GridCounts.PricePhysical
public import GridCounts.PriceWeightedGood
import Mathlib.Tactic

/-! # Summing the price inequalities over the windows

For oracle/notes/ratio-one-general.md §5, conclusions of Theorems 2 and 3.
On a flagged window charge the positive-price Gaussian count for the
lower bound and the sample count for the upper bound. Each direction
pays for one flagged sum, one centred sum, the cost error and the
difference of means.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {n : ℕ} {G R C A D H ω h ε : ℝ} {ι : Type} [Fintype ι]
  {w : ι → CountWindow (cubeTime n) (G/cubeTime n) R}
  (a : CountExperiment f n C A w) {g : (Fin n → ℝ) → ℝ → ℝ}
  {S : ι → (Fin n → ℝ) → ℝ} {E : ι → Set ((Fin n → ℝ) × (∀ i, (w i).Path))}

theorem CountExperiment.price_accurate_of_bounds (hf : H1Density f) (hΛ : 1 ≤ G/cubeTime n)
    (hH : 0 ≤ H) (hh : 0 < h) (hε : 0 < ε)
    (hc : Fintype.card ι ≤ cubeTime n) (hl : ∀ i, (w i).l ∈ latticeSites 0 (1/G))
    (z : (Fin n → ℝ) × (∀ i, (w i).Path))
    (he : EqOn (leftCDF z.1) (observedMass n (draw n z.1)) (latticeSites 0 (1/G)))
    (hm : ∀ i, WindowMeans f (cubeTime n) (G/cubeTime n) (w i).x R (S i z.1) (2*h) ε)
    (hgood : a.PriceGood D H ω h (h*ε/2) ε E g S z) :
    PriceAccurate f G w (g z.1) h (4*ε) z.1 := by
  intro m hfit
  let k := fun i => m i - 1
  let M := fun i => (G/cubeTime n)^(-(1:ℝ)/5)*((m i:ℝ)-1)
  let U := fun i => (E i).indicator (fun u => (w i).count f h (u.2 i,S i u.1)) z
  let V := fun i => (E i).indicator (fun _ => (k i:ℝ)/(G/cubeTime n)^((1:ℝ)/5)) z
  have hbins (i) := (w i).sample_bins (hl i) he (hfit i)
  have hu : (∑ i, U i) ≤ ε*cubeTime n := hgood.gaussian h (by simp)
  have hv : (∑ i, V i) ≤ ε*cubeTime n := hgood.fits k fun i _ => (hbins i).1
  have hcell (i) :
      (w i).count f h (z.2 i,S i z.1) - ε ≤ M i + U i ∧
      M i ≤ (w i).count f (-h) (z.2 i,S i z.1) + ε + V i := by
    by_cases hi : z ∈ E i
    · have heq : M i = (k i:ℝ)/(G/cubeTime n)^((1:ℝ)/5) := by
        rw [show (k i:ℝ) = (m i:ℝ)-1 from (hbins i).2,← inv_mul_eq_div,
          ← rpow_neg (w i).grid.mesh.le,← neg_div]
      have hpos : 0 ≤ M i := by
        rw [heq]
        exact div_nonneg (Nat.cast_nonneg _) (rpow_pos_of_pos (w i).grid.mesh _).le
      simp only [U,V,indicator_of_mem hi,← heq]
      exact ⟨by linarith only [hε,hpos],
        le_add_of_nonneg_left (add_nonneg ((w i).count_nonneg ..) hε.le)⟩
    obtain ⟨hg,hq,hd⟩ := hgood.slopes i
    simp only [U,V,indicator_of_notMem hi,add_zero]
    exact (w i).price_sandwich hf hΛ hH hh le_rfl (hl i) he (hgood.control i hi) hg hq hd (hfit i)
  have hmean (i) := a.price_mean_bounds (S := S) hf hh.le i z (hm i)
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hcell i).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hcell i).2
  have hplus := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hmean i).1
  have hminus := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hmean i).2
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hlo hhi hplus hminus
  have hsum : (∑ i, M i) =
      (G/cubeTime n)^(-(1:ℝ)/5) * ((∑ i, (m i:ℝ)) - (Fintype.card ι:ℝ)) := by
    simp [M,← Finset.mul_sum,Finset.sum_sub_distrib]
  have hsize := mul_le_mul_of_nonneg_right hc hε.le
  rw [← hsum]
  constructor
  · linarith only [hlo,hplus,hu,hsize,(abs_le.mp (hgood.centered h (by simp))).1]
  · linarith only [hhi,hminus,hv,hsize,(abs_le.mp (hgood.centered (-h) (by simp))).2]

end OracleCount.GridCone
