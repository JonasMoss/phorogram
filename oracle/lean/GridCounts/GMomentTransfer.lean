module
public import GridCounts.GMomentBound
public import GridCounts.GaussWindow
import Mathlib.Tactic

/-! # Transfer from the sample maximum to a Gaussian count

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). The coupling
can use any realization of the Gaussian window law. Its exceptional
event costs at most k² times its probability.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {l r T Λ x R : ℝ} {t : Fin (k+1) → Icc l r}
variable {f : ℝ → ℝ} {P : Measure (WindowPath l r)}

theorem WindowGaussian.drift_law [IsProbabilityMeasure P]
    (hp : WindowGaussian f l r T P) (hf : H1Density f)
    (ht : WindowGrid T Λ x R t) (s : ℝ) :
    P.map (driftPath f T x s t) =
      (normalProduct (gridDrift f T x s t) (gridVariance f T t)).map gridPath := by
  have hi := ht.increasing.monotone
  rw [Measure.map_congr (hp.driftPath_ae hf ht.left ht.right hi ht.start x s),
    ← Measure.map_map measurable_gridPath (measurable_gridIncrements _ _),
    (hp.grid_law hf ht.left ht.right hi _).map_eq]

theorem WindowGrid.cells_le (h : WindowGrid T Λ x R t) {n : ℕ} (hR : 2*R ≤ T)
    (hT : T*Λ ≤ n) : (k:ℝ) ≤ n :=
  h.size.trans ((mul_le_mul_of_nonneg_right hR h.mesh.le).trans hT)

theorem moment_transfer {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α} {X : Ω → α}
    {Y : Ω → Fin (k+1) → ℝ} {V : α → ℝ} {E : Set Ω} {B K s p : ℝ} {n : ℕ}
    (ht : WindowGrid T Λ x R t) (hk : 0 < k) (hΛ : 1 ≤ Λ) (hkn : (k:ℝ) ≤ n)
    (hX : MeasurePreserving X μ ν) (hY : Measurable Y)
    (hi : Integrable (fun z => V z ^ 2) ν) (hb : ∫ z, V z ^ 2 ∂ν ≤ B)
    (he : MeasurableSet E) (hE : μ.real E ≤ K/(n:ℝ)^2)
    (h : ∀ᵐ ω ∂μ, ω ∉ E → gaussBins Λ s p (Y ω) ≤ 3 * V (X ω)) :
    binMoment (μ.map Y) Λ s p 2 ≤ 9*B + K := by
  have hn : 0 < (n:ℝ) := (Nat.cast_pos.mpr hk).trans_le hkn
  have hbad : μ.real E * (k:ℝ)^2 ≤ K := calc
    _ ≤ μ.real E * (n:ℝ)^2 := by gcongr
    _ ≤ K := (le_div_iff₀ (by positivity)).mp hE
  have hvi : Integrable (fun ω => V (X ω) ^ 2) μ := hX.integrable_comp_of_integrable hi
  have hv : (∫ ω, V (X ω) ^ 2 ∂μ) ≤ B := by
    rw [← hX.map_eq] at hi hb
    rwa [integral_map hX.aemeasurable hi.aestronglyMeasurable] at hb
  have hfi : Integrable (fun ω => gaussBins Λ s p (Y ω) ^ 2) μ :=
    (show MeasurePreserving Y μ (μ.map Y) from ⟨hY,rfl⟩).integrable_comp_of_integrable
      (gaussBins_integrable hk ht.mesh s p _ 2)
  unfold binMoment
  rw [integral_map hY.aemeasurable ((measurable_gaussBins hk ht.mesh s p).pow_const 2).aestronglyMeasurable]
  refine (integral_mono_ae hfi ((hvi.const_mul 9).add
    ((integrable_const ((k:ℝ)^2)).indicator he)) ?_).trans ?_
  swap
  · simp only [Pi.add_apply]
    rw [integral_add (hvi.const_mul _) ((integrable_const _).indicator he),
      integral_const_mul, integral_indicator_const _ he,smul_eq_mul]
    exact add_le_add (by gcongr) hbad
  filter_upwards [h] with ω hω
  simp only [Pi.add_apply]
  by_cases hmem : ω ∈ E
  · rw [indicator_of_mem hmem]
    exact (pow_le_pow_left₀ (gaussBins_nonneg ht.mesh s p _)
      (ht.bin_bound hk hΛ s p _) 2).trans (le_add_of_nonneg_left (by positivity))
  rw [indicator_of_notMem hmem,add_zero]
  exact (pow_le_pow_left₀ (gaussBins_nonneg ht.mesh s p _) (hω hmem) 2).trans_eq (by ring)

end OracleCount.GridCone
