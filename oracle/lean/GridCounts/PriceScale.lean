module
public import GridCounts.PriceScalePath
public import GridCounts.GaussBinMoment
public import GridCounts.GaussWindow
import Mathlib.Tactic

/-! # The reference mean as a finite unit-slope count

For oracle/notes/ratio-one-general.md §3, (3.2), and §5, Theorem 2.
The Brownian increments at spacing d/Λ, multiplied by √(f(x)/d),
have variance f(x)/Λ. Integrate the pathwise count identity under
this exact change of law.
-/

open Real Set MeasureTheory OracleCount.Penalised.Local
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {Λ σ : ℝ} {f : ℝ → ℝ} {x : ℝ}

theorem price_grid_law (k : ℕ) (hΛ : 0 < Λ) (hf : 0 < f x) {d : ℝ} (hd : 0 < d) :
    MeasurePreserving (fun p => √(f x/d) • lineGrid k 0 (d/Λ) p) lineLaw
      (latticeLaw k f x Λ) := by
  have hs : MeasurePreserving (fun z => √(f x/d) • z)
      (normalProduct (0 : Fin k → ℝ) (fun _ => (d/Λ).toNNReal))
      (normalProduct 0 (refVariance k f x Λ)) := by
    refine ⟨by fun_prop,?_⟩
    rw [normalProduct_map_scale]
    congr 1
    funext i
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_mk,refVariance,
      Real.coe_toNNReal _ (div_pos hd hΛ).le,Real.coe_toNNReal _ (div_pos hf hΛ).le,
      sq_sqrt (div_pos hf hd).le]
    field_simp
  have hg : MeasurePreserving gridPath (normalProduct 0 (refVariance k f x Λ))
      (latticeLaw k f x Λ) := ⟨measurable_gridPath,rfl⟩
  simpa only [Function.comp_def,lineGrid_eq,gridPath_smul] using
    hg.comp (hs.comp (lineSteps_law k 0 (div_pos hd hΛ)))

/-- A finite identity at every nonzero slope and signed price. -/
theorem price_scale (hk : 0 < k) (hΛ : 0 < Λ) (hf : 0 < f x) (hσ : σ ≠ 0) (β : ℝ) :
    binMoment (latticeLaw k f x Λ) Λ σ (β*Λ^(-(6:ℝ)/5)) 1 =
      Λ^(-(1:ℝ)/5) * ∫ p, (lineBins k (priceMesh Λ (f x) σ) (priceTilt (f x) σ β) p:ℝ)
        ∂lineLaw := by
  have hd : 0 < (σ^2/f x)^((1:ℝ)/3) := by positivity
  have hm := price_grid_law k hΛ hf hd
  rw [binMoment,← hm.map_eq,integral_map hm.aemeasurable
    ((measurable_gaussBins hk hΛ σ _).pow_const 1).aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [pow_one]
  exact gaussBins_line hΛ hf hσ β hd rfl p

end OracleCount.GridCone
