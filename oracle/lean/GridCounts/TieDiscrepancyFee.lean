module
public import GridCounts.TieDiscrepancy
public import GridCounts.TieProbability
public import KernelSlope.Risk
import Mathlib.Tactic

/-! # Measurability of the empirical and Gaussian count discrepancy

For oracle/notes/ratio-one-general.md, §5, Step 3a(e).
Both targets may depend on the sample. Only the Gaussian path
enters through the second coordinate of the joint law.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set ℝ} {l r : ℝ} {n : ℕ}

theorem measurable_countGap_histogram {M N g q : Ω → ℝ → ℝ}
    (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (hM : ∀ u ∈ S ∩ Icc l r, Measurable (fun ω => M ω u))
    (hN : ∀ u ∈ S ∩ Icc l r, Measurable (fun ω => N ω u))
    (hg : Measurable (Function.uncurry g)) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun ω =>
      countGap S l r (histogramFee (M ω) (g ω) 0) (histogramFee (N ω) (q ω) 0)) := by
  apply measurable_countGap (U := fun ω => histogramFee (M ω) (g ω) 0)
    (V := fun ω => histogramFee (N ω) (q ω) 0) hs hl hr hlr
  · intro a ha b hb hab
    simpa only [tieFee,Nat.cast_one,one_mul] using
      (measurable_tieFee (n := 1) (M := M) hab (hM a ha) (hM b hb) hg)
  · intro a ha b hb hab
    simpa only [tieFee,Nat.cast_one,one_mul] using
      (measurable_tieFee (n := 1) (M := N) hab (hN a ha) (hN b hb) hq)

theorem measurable_leftCDF_at (u : ℝ) :
    Measurable (fun X : Fin n → ℝ => leftCDF X u) := by
  unfold leftCDF
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

theorem measurable_kernelPilot (b : ℝ) :
    Measurable (Function.uncurry (kernelPilot (n := n) b)) := by
  unfold Function.uncurry kernelPilot refKernel
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  refine Measurable.tsum fun m => ?_
  exact Continuous.measurable (by unfold gaussKernel; fun_prop)

theorem measurable_window_countGap {g : (Fin n → ℝ) → ℝ → ℝ} {σ : (Fin n → ℝ) → ℝ}
    (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (f : ℝ → ℝ) (T x : ℝ) (hg : Measurable (Function.uncurry g)) (hσ : Measurable σ) :
    Measurable (fun z : (Fin n → ℝ) × WindowPath l r =>
      countGap S l r (histogramFee (leftCDF z.1) (g z.1) 0)
        (histogramFee (stepGaussian f T z.2) (stepLine f x (σ z.1)) 0)) := by
  refine measurable_countGap_histogram (Ω := (Fin n → ℝ) × WindowPath l r)
    (M := fun z => leftCDF z.1)
    (N := fun z => stepGaussian f T z.2) (g := fun z => g z.1)
    (q := fun z => stepLine f x (σ z.1)) hs hl hr hlr ?_ ?_ ?_ ?_
  · exact fun u _ => (measurable_leftCDF_at u).comp measurable_fst
  · intro u _
    unfold stepGaussian
    split <;> exact Continuous.measurable (by fun_prop)
  · exact hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  · unfold Function.uncurry stepLine
    fun_prop

end OracleCount.GridCone
