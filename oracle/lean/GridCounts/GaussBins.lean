module
public import GridCounts.GaussRead
public import GridCounts.GaussCount
import Mathlib.Tactic

/-! # The normalized count on a finite Gaussian window

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). We take the
smallest number of bins in a tie. Its finite-grid bound proves
integrability at each fixed mesh. A bound uniform in the mesh is a
separate question.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {Λ s σ : ℝ}

/-- The normalized count √w N, with p the full price per bin. -/
def gaussBins (Λ s p : ℝ) (z : Fin (k+1) → ℝ) : ℝ :=
  leastBins (latticeSites 0 (1/Λ)) (fee (readGrid Λ z) (fun t => s*t) p) 0 ((k:ℝ)/Λ) /
    Λ^((1:ℝ)/5)

theorem gaussBins_nonneg (hΛ : 0 < Λ) (s p : ℝ) (z : Fin (k+1) → ℝ) :
    0 ≤ gaussBins Λ s p z := by
  unfold gaussBins
  positivity

theorem measurable_gaussBins (hk : 0 < k) (hΛ : 0 < Λ) (s p : ℝ) :
    Measurable (gaussBins (k := k) Λ s p) := by
  obtain ⟨ha,hb,hab,hs⟩ := grid_sites hk hΛ
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (measurable_leastBins (F := fun z => fee (readGrid (k := k) Λ z) (fun t => s*t) p)
      (measurable_grid_fee Λ s p) (countable_range _) ha hb hab hs)).div_const _

theorem gaussBins_integrable (hk : 0 < k) (hΛ : 0 < Λ) (s p : ℝ)
    (P : Measure (Fin (k+1) → ℝ)) [IsFiniteMeasure P] (j : ℕ) :
    Integrable (fun z => gaussBins Λ s p z ^ j) P := by
  obtain ⟨ha,hb,hab,hs⟩ := grid_sites hk hΛ
  let A := latticeSites 0 (1/Λ) ∩ Icc 0 ((k:ℝ)/Λ)
  refine (integrable_const ((A.ncard / Λ^((1:ℝ)/5)) ^ j)).mono'
    ((measurable_gaussBins hk hΛ s p).pow_const j).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (gaussBins_nonneg hΛ s p z) _)]
  apply pow_le_pow_left₀ (gaussBins_nonneg hΛ s p z)
  unfold gaussBins
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold leastBins
  refine (Nat.sub_le _ _).trans ?_
  obtain ⟨x,n,hx,hy,hbest,he⟩ :=
    (optimalCounts_attained (fee (readGrid Λ z) (fun t => s*t) p) ha hb hab hs).1
  rw [← he]
  exact ncard_le_ncard (hbest.knots_subset hx hy) hs

theorem gaussBins_antitone (hk : 0 < k) (hΛ : 0 < Λ) (s : ℝ) (z : Fin (k+1) → ℝ) :
    Antitone (fun p => gaussBins Λ s p z) := by
  obtain ⟨ha,hb,hab,hs⟩ := grid_sites hk hΛ
  intro p q h
  rcases h.eq_or_lt with rfl|hp
  · exact le_rfl
  obtain ⟨x,hx,hx',h₁⟩ := leastBins_attained (fee (readGrid Λ z) (fun t => s*t) p) ha hb hab hs
  obtain ⟨y,hy,hy',h₂⟩ := leastBins_attained (fee (readGrid Λ z) (fun t => s*t) q) ha hb hab hs
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (h₁.count_antitone h₂ (hx.trans hy.symm) (hx'.trans hy'.symm) hp)) (by positivity)

theorem gaussBins_scale (hs : s ≠ 0) (hσ : σ ≠ 0) (Λ p : ℝ) (z : Fin (k+1) → ℝ) :
    gaussBins Λ σ ((σ/s)^2 * p) (|σ/s| • z) = gaussBins Λ s p z := by
  unfold gaussBins leastBins
  rw [readGrid_smul,optimalCounts_scale hs hσ]

end OracleCount.GridCone
