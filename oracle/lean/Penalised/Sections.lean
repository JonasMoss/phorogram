module
public import Penalised.Series
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic

/-! Slice a convex path functional along an independent Gaussian coordinate.
The other coordinates only need measurable dependence. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem convex_ae {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) :
    ∀ᵐ t ∂volume, DifferentiableAt ℝ f t := by
  have h₁ (n : ℕ) : ∀ᵐ t ∂volume, |t| < (n:ℝ) → DifferentiableAt ℝ f t := by
    obtain ⟨K,hK⟩ := ((h.locallyLipschitzOn isOpen_univ).mono
      (subset_univ (Icc (-(n:ℝ)) n))).exists_lipschitzOnWith_of_compact isCompact_Icc
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with t ht htn
    obtain ⟨a,b⟩ := abs_lt.mp htn
    exact (ht ⟨a.le,b.le⟩).differentiableAt (Icc_mem_nhds a b)
  filter_upwards [ae_all_iff.mpr h₁] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  exact ht n hn

theorem coord_ac {r : ℝ} (hr : 0 < r) :
    wiener.map (fun W => W r / r) ≪ volume := by
  let a : ℝ≥0 := ⟨r, hr.le⟩
  have h := gaussianReal_div_const (wiener_brownian.hasLaw_eval a) r
  change wiener.map (fun W => W (a:ℝ) / r) ≪ volume
  rw [h.map_eq]
  apply gaussianReal_absolutelyContinuous
  exact div_ne_zero (show a ≠ 0 from ne_of_gt hr)
    (show (⟨r^2,sq_nonneg r⟩ : ℝ≥0) ≠ 0 from ne_of_gt (sq_pos_of_pos hr))

theorem slice_ae (F : Path → ℝ) (v : Path) (hF : Measurable F)
    (hc : ∀ W : Path, ConvexOn ℝ univ (fun t : ℝ => F (W + t • v)))
    (X : Path → ℝ) (hx : Measurable X) (hac : wiener.map X ≪ volume)
    (hi : IndepFun (fun W : Path => W - X W • v) X wiener) :
    ∀ᵐ W ∂wiener, DifferentiableAt ℝ (fun t : ℝ => F (W + t • v)) 0 := by
  let Y := fun W : Path => W - X W • v
  have hy : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t).sub (hx.mul_const (v t))
  let g : Path → C(ℝ,ℝ) := fun W =>
    ⟨fun t => F (W + t • v), continuousOn_univ.mp ((hc W).continuousOn isOpen_univ)⟩
  have hg : Measurable g := ContinuousMap.measurable_iff_eval.mpr fun t =>
    hF.comp (show Measurable (fun W : Path => W + t • v) by fun_prop)
  let P := fun z : Path × ℝ => DifferentiableAt ℝ (g z.1) z.2
  have hm : MeasurableSet {z | P z} :=
    ((hg.comp measurable_fst).prodMk measurable_snd)
      (measurableSet_of_differentiableAt_with_param ℝ
        (f := fun f : C(ℝ,ℝ) => fun t => f t) continuous_eval)
  have hh : ∀ᵐ z ∂wiener.map (fun W => (Y W,X W)), P z := by
    rw [hi.map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable,
      Measure.ae_prod_iff_ae_ae hm]
    exact Eventually.of_forall fun W => (convex_ae (hc W)).filter_mono hac.ae_le
  filter_upwards [ae_of_ae_map (hy.prodMk hx).aemeasurable hh] with W hw
  change DifferentiableAt ℝ (fun t : ℝ => F (Y W + t • v)) (X W) at hw
  rw [← add_zero (X W)] at hw
  have hh' := hw.comp (f := fun t : ℝ => X W + t) 0
    (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => X W + t) 0)
  simpa only [Function.comp_def, Y, add_smul, ← add_assoc, sub_add_cancel] using hh'

end OracleCount.Penalised.Local
