module
public import GridCounts.StableSlideSection
import Mathlib.Tactic

/-! # Comparing the number of near ties with a later improvement

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Integrate over the exterior trace. The candidate neighbors and outgoing direction may depend on the full sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slideSample (b c z : ℝ) (E : Set ((ℝ → ℝ) × ℝ)) : Set (Path × Path) :=
  {w | (outsideTrace b c w, linePath w z - linePath w 0) ∈ E}

theorem measurableSet_slideSample (b c z : ℝ) {E : Set ((ℝ → ℝ) × ℝ)} (he : MeasurableSet E) :
    MeasurableSet (slideSample b c z E) := by
  exact he.preimage ((measurable_outsideTrace b c).prodMk
    (show Measurable (fun w => linePath w z - linePath w 0) by unfold linePath; fun_prop))

variable {S : Set ℝ} {l r D γ η b c h z u : ℝ}

theorem slide_bridge_sum (hf : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (hD : 0 < D) (hu : 0 < u) (hh : 0 < h) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hb : 0 ≤ b) (hbz : b < z) (hz : z-b ≤ (c-b)/4) (I : Finset ℝ)
    (hsep : ∀ p ∈ I, ∀ q ∈ I, p < q → u ≤ q-p)
    (hs : ∀ p ∈ I, b < p ∧ p < z ∧ z-b ≤ 4*(p-b) ∧ z-p ≤ h ∧
      z-p ≤ D/4 ∧ 16*(γ+η) < D^2*(z-p)) :
    ∑ p ∈ I, lineLaw.real (slideSample b c p (slideReady S l r D γ b c h p)) ≤
      slideFactor D γ u * lineLaw.real (slideSample b c z (slideGain S l r η z)) := by
  have hzc : z < c := by linarith
  let μ := lineLaw.map (outsideTrace b c)
  let E := slideReady S l r D γ b c h
  let F := slideGain S l r η z
  have hE (p) : MeasurableSet (E p) := measurableSet_slideReady hf hD
  have hF : MeasurableSet F := (measurableSet_slideFloor hf η z).compl
  let G (p : ℝ) (W : ℝ → ℝ) := (slideLaw W b c p).real {y | (W,y) ∈ E p}
  let H (W : ℝ → ℝ) := (slideLaw W b c z).real {Y | (W,Y) ∈ F}
  have he (p) (hp : p ∈ I) : lineLaw.real (slideSample b c p (E p)) = ∫ W, G p W ∂μ :=
    slide_bridge_mass hb (hs p hp).1 ((hs p hp).2.1.trans hzc) _ (hE p)
  have hi (p) (hp : p ∈ I) : Integrable (G p) μ :=
    slide_bridge_integrable hb (hs p hp).1 ((hs p hp).2.1.trans hzc) _ (hE p)
  have hf' : lineLaw.real (slideSample b c z F) = ∫ W, H W ∂μ :=
    slide_bridge_mass hb hbz hzc _ hF
  have hj : Integrable H μ := slide_bridge_integrable hb hbz hzc _ hF
  rw [sum_congr rfl he,← integral_finsetSum _ hi,hf',← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ hi) (hj.const_mul _)
    (slide_section hf hl hr hD hu hh hγ hη hz I hsep hs)

end OracleCount.GridCone
