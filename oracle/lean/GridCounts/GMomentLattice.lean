module
public import GridCounts.GMomentDrift
public import GridCounts.GMomentCells
public import GridCounts.GMomentCompare
public import GridCounts.GMomentRate
import Mathlib.Tactic

/-! # Uniform second moment in the centered lattice problem D

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). Compare D
with the drifted problem at slope f'(x). On a box of logarithmic
standardized increments the density ratio is at most exp(1). A tail
estimate pays for the entire grid count on the complement.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ}
  {a R β₀ : ℝ} {L : ℝ≥0}

private theorem box_remainder {n k : ℕ} (hn : 0 < n) (hkn : (k:ℝ) ≤ n) :
    (k:ℝ)^2 * ((k:ℝ)*(4/(n:ℝ)^4)) ≤ 4 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)^2 * ((n:ℝ)*(4/(n:ℝ)^4)) := by gcongr
    _ = 4/(n:ℝ) := by field_simp
    _ ≤ 4 := div_le_self (by norm_num) h1

/-- The bound holds for every signed price in the allowed range,
even at a center where the true slope vanishes. -/
theorem lattice_second (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hg : SampleRegime cubeTime G) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hR : 0 ≤ R) (hb : 0 ≤ β₀) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      let Λ := G n/T
      ∀ {k : ℕ} {l r x β : ℝ} {t : Fin (k+1) → Icc l r},
        WindowGrid T Λ x R t → 0 < k → x ∈ Ioo (0:ℝ) 1 → |β| ≤ β₀ →
        binMoment (latticeLaw k f x Λ) Λ (deriv f x) (β*Λ^(-(6:ℝ)/5)) 2 ≤ B := by
  obtain ⟨C,hC,hcell⟩ := moment_cells hf hp hl hR
  obtain ⟨D,hD⟩ := visit_density_slope hf
  obtain ⟨B,hB,hb'⟩ := drift_second hf hp hg ha hG hR hD.nonneg hb
  refine ⟨exp 1 * B + 4,by positivity,?_⟩
  filter_upwards [hb',moment_box_rate hg ha hG R C hR hC.le,moment_mesh hg R,
    hg.fine.eventually_ge_atTop 1,eventually_gt_atTop 0] with n hbn hr hmesh hΛ hn
  intro T Λ k l r x β t ht hk hx hβ
  obtain ⟨hv,hw,hv',hm⟩ := hcell ht hΛ hx
  obtain ⟨hlog,hd,hsize⟩ := hr
  let p := β*Λ^(-(6:ℝ)/5)
  let s := deriv f x
  let F := fun z : Fin k → ℝ => gaussBins Λ s p (gridPath z) ^ 2
  have hme := (measurable_gaussBins hk ht.mesh s p).pow_const 2
  have hF : Measurable F := hme.comp measurable_gridPath
  have hc := moment_compare hv hw (div_nonneg hC.le ht.time.le) hd hn hlog
    (hsize k ht.size) hv' hm F hF (fun _ => sq_nonneg _) (fun z =>
      pow_le_pow_left₀ (gaussBins_nonneg ht.mesh s p _) (ht.bin_bound hk hΛ s p _) 2)
  have hU := hbn ht hk (hD.bound x hx) hβ
  have hkn := ht.cells_le hmesh.1 hmesh.2
  unfold latticeLaw binMoment
  unfold binMoment at hU
  rw [integral_map measurable_gridPath.aemeasurable hme.aestronglyMeasurable] at hU ⊢
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hU (exp_pos 1).le)
    (box_remainder hn hkn))

end OracleCount.GridCone
