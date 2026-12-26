module
public import Penalised.FastScanEntrance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! The earlier part of a pinned coordinate can be sampled by independently
refreshing a zero-endpoint bridge, then adding the interpolated height. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanEarly
open MeasureTheory ProbabilityTheory Set Filter Real ScanSplit ScanShift ScanEntrance
open ScanBessel ScanUnit OracleCount.Penalised.Local
open scoped NNReal

def early (j : ℝ) (W : Local.Path) : Local.Path :=
  ⟨fun t => W (probe j t) - probe j t / j * W j, by fun_prop⟩

variable {j D : ℝ}

theorem measurable_early (j : ℝ) : Measurable (early j) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [early,ContinuousMap.coe_mk]
  fun_prop

private theorem joint (hj : 0 < j) (hd : 0 < D) :
    IsGaussianProcess (Sum.elim (fun t : ℝ => fun W => early j W t)
      (fun _ : Unit => height j D)) wiener := by
  apply wiener_brownian.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
  let a : ℝ≥0 := ⟨j,hj.le⟩
  let b : ℝ≥0 := ⟨j+D,by positivity⟩
  rintro (t|_)
  · let s : ℝ≥0 := ⟨probe j t,le_min (le_max_right _ _) hj.le⟩
    exact ⟨{s,a},
      { toFun x := x ⟨s,by simp⟩ - probe j t / j * x ⟨a,by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },by intro; rfl⟩
  exact ⟨{a,b},
    { toFun x := x ⟨a,by simp⟩ - j/(j+D) * x ⟨b,by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring },by intro; rfl⟩

private theorem L2 {t : ℝ} (ht : 0 ≤ t) : MemLp (fun W : Local.Path => W t) 2 wiener :=
  (wiener_brownian.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ⟨t,ht⟩).memLp_two

private theorem cov_zero (hj : 0 < j) {s : ℝ} (hs : j ≤ s) (t : ℝ) :
    cov[fun W => early j W t,fun W => W s; wiener] = 0 := by
  have h := wiener_brownian.toIsPreBrownianReal
  have ht : 0 ≤ probe j t := le_min (le_max_right _ _) hj.le
  have hb : probe j t ≤ j := min_le_right _ _
  have hp := hj.le.trans hs
  simp only [early,ContinuousMap.coe_mk]
  rw [covariance_fun_sub_left (L2 ht) ((L2 hj.le).const_mul _) (L2 hp),covariance_const_mul_left]
  erw [h.covariance_eval ⟨_,ht⟩ ⟨s,hp⟩,h.covariance_eval ⟨j,hj.le⟩ ⟨s,hp⟩]
  change min (probe j t) s - probe j t / j * min j s = 0
  rw [min_eq_left (hb.trans hs),min_eq_left hs,div_mul_cancel₀ _ hj.ne',sub_self]

theorem early_indep (hj : 0 < j) (hd : 0 < D) :
    IndepFun (early j) (height j D) wiener := by
  have hi : IndepFun (fun W : Local.Path => fun t : ℝ => early j W t)
      (fun W => fun _ : Unit => height j D W) wiener := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero (joint hj hd)
      (fun t => ((ContinuousMap.measurable_eval t).comp (measurable_early j)).aemeasurable)
      (fun _ => (height_law hj hd).aemeasurable) ?_
    intro t _
    have hx : MemLp (fun W => early j W t) 2 wiener :=
      ((joint hj hd).hasGaussianLaw_eval (.inl t)).memLp_two
    change cov[fun W => early j W t, height j D; wiener] = 0
    unfold height
    rw [covariance_fun_sub_right hx (L2 hj.le) ((L2 (add_pos hj hd).le).const_mul _),
      covariance_const_mul_right,cov_zero hj le_rfl,cov_zero hj (by linarith),mul_zero,sub_zero]
  have hm : Measurable[MeasurableSpace.comap
      (fun W : Local.Path => fun t => early j W t) inferInstance] (early j) := by
    let : MeasurableSpace Local.Path := MeasurableSpace.comap
      (fun W : Local.Path => fun t => early j W t) inferInstance
    have hm : Measurable (fun W : Local.Path => fun t => early j W t) :=
      measurable_iff_comap_le.mpr le_rfl
    exact ContinuousMap.measurable_iff_eval.mpr fun t => (measurable_pi_apply t).comp hm
  have hi' := hi.comp measurable_id (measurable_pi_apply ())
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left
    ((IndepFun_iff_Indep _ _ _).mp hi') (measurable_iff_comap_le.mp hm))

def residual (j : ℝ) := wiener.map (early j)
instance (j : ℝ) : IsProbabilityMeasure (residual j) :=
  by constructor; rw [residual,Measure.map_apply (measurable_early j) MeasurableSet.univ,preimage_univ,measure_univ]

theorem scalar_joint (hj : 0 < j) (hd : 0 < D) (v : ℝ) :
    MeasurePreserving (fun W => (early j W, coord (j+D) v j W)) wiener
      ((residual j).prod (gaussian (varianceAt j D) (j/(j+D)*v))) := by
  have h := coord_law hj hd v
  have hi : IndepFun (early j) (coord (j+D) v j) wiener := by
    refine ((early_indep hj hd).comp measurable_id
      (measurable_id.add_const (j/(j+D)*v))).congr .rfl ?_
    filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hw
    change W 0 = 0 at hw
    simp only [Function.comp_apply,id_eq,coord,ScanBessel.incr,height,hw,sub_zero]
    ring
  refine ⟨(measurable_early j).prodMk h.measurable,?_⟩
  rw [hi.map_prod_eq_prod_map_map (measurable_early _).aemeasurable
    h.measurable.aemeasurable,h.map_eq]
  rfl

theorem interpolate (hj : 0 < j) (D v : ℝ) (W : Local.Path) (hW : W 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 j) :
    coord (j+D) v t W = early j W t + t/j*coord (j+D) v j W := by
  have he : probe j t = t := by simp [probe,max_eq_left ht.1,min_eq_left ht.2]
  simp only [coord,early,ContinuousMap.coe_mk,he,ScanBessel.incr,hW,sub_zero]
  field_simp
  ring

end OracleCount.Penalised.Extreme.Fast.ScanEarly
