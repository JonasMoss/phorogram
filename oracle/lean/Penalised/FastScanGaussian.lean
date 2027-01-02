module
public import Penalised.FastScanMix
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Gaussian recursion for the ordinary Wiener process. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanGaussian
open MeasureTheory ProbabilityTheory Filter Topology Set Real ScanPassage ScanFDD ScanBarrier ScanChain
open ScanMix
open OracleCount.Penalised.Local hiding V
open scoped NNReal

variable {A T a b m z : ℝ} {l : List Test}

def advance (s : ℝ) (W : Path) : Path :=
  ⟨fun t => W (s+max t 0) - W s, by fun_prop⟩

theorem advance_meas (s : ℝ) : Measurable (advance s) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [advance,ContinuousMap.coe_mk]
  fun_prop

theorem advance_map (hz : 0 ≤ z) : wiener.map (advance z) = wiener := by
  refine Eq.trans (Measure.map_congr ?_) (scaledPath_map wiener_brownian hz zero_lt_one)
  filter_upwards with W
  have hc : Continuous (fun t =>
      clock (fun s : ℝ≥0 => fun X : Path => X s) z 1 t W) := by
    unfold clock
    fun_prop
  ext t
  rw [scaledPath,dite_eq_left hc]
  simp [clock,advance,Real.coe_toNNReal _ hz,Real.coe_toNNReal']

theorem past_future (hz : 0 ≤ z) :
    HasLaw (fun W : Path => (W z,advance z W)) ((gaussianReal 0 z.toNNReal).prod wiener)
      wiener := by
  have he : HasLaw (fun W : Path => W z) (gaussianReal 0 z.toNNReal) wiener := by
    simpa only [Real.coe_toNNReal _ hz] using
      (wiener_brownian.toIsPreBrownianReal.hasLaw_eval z.toNNReal)
  refine IndepFun.hasLaw_prod he ⟨(advance_meas z).aemeasurable,advance_map hz⟩ ?_
  let s : ℝ≥0 := ⟨z,hz⟩
  let past := fun W : Path => fun u : Iic s => W u.val
  let fut := fun W : Path => fun u : ℝ≥0 => W (s+u : ℝ≥0) - W s
  have h : IndepFun past fut wiener :=
    (wiener_brownian.toIsPreBrownianReal.indepFun_shift s).symm
  refine (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp h)
      (measurable_iff_comap_le.mp ?_) (measurable_iff_comap_le.mp ?_))
  · exact (measurable_pi_apply (⟨s,le_rfl⟩ : Iic s)).comp (show Measurable[
      MeasurableSpace.comap past inferInstance] past from measurable_iff_comap_le.mpr le_rfl)
  refine (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _
    (MeasurableSpace.comap fut inferInstance) (advance z)).mpr fun t => ?_
  exact (measurable_pi_apply (⟨max t 0, le_max_right ..⟩ : ℝ≥0)).comp (show Measurable[
      MeasurableSpace.comap fut inferInstance] fut from measurable_iff_comap_le.mpr le_rfl)

theorem normal_int (hz : 0 < z) (a : ℝ) {F : ℝ → ENNReal} (hf : Measurable F) :
    (∫⁻ x, F (a+x) ∂gaussianReal 0 z.toNNReal) = ∫⁻ b, gaussian z a b * F b := by
  rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hz).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) (by fun_prop)]
  symm
  rw [← lintegral_add_left_eq_self _ a]
  simp only [Pi.mul_apply,gaussian,gaussianPDF_def,phi_eq hz,add_sub_cancel_left]

@[fun_prop]
theorem G_meas {Ω : Type*} [MeasurableSpace Ω] (l : List Test) (A T : ℝ)
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => G l A T (a x) (b x)) := by
  induction l generalizing A Ω with
  | nil => simp only [G]; unfold gaussian phi; fun_prop
  | cons g l ih =>
    simp only [G]
    refine Measurable.lintegral_prod_right ?_
    refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · fun_prop
    · unfold gaussian phi; fun_prop
    exact ih g.time measurable_snd (hb.comp measurable_fst)

def read (l : List Test) (A T a : ℝ) (W : Path) (F : ℝ → ENNReal) :=
  ENNReal.ofReal (observe l (fun t => a + W (t-A))) * F (a + W (T-A))

@[fun_prop]
theorem read_meas {Ω : Type*} [MeasurableSpace Ω] (l : List Test) (A T : ℝ)
    {a : Ω → ℝ} {W : Ω → Path} {F : ℝ → ENNReal} (ha : Measurable a)
    (hw : Measurable W) (hf : Measurable F) :
    Measurable (fun x => read l A T (a x) (W x) F) :=
  (observe_meas (p := fun x t => a x + W x (t-A))
    (fun _ => ha.add (ContinuousMap.measurable_iff_eval.mp hw _)) l).ennreal_ofReal.mul
      (hf.comp (ha.add (ContinuousMap.measurable_iff_eval.mp hw _)))

theorem read_advance {g : Test} (hl : ordered l g.time T) (a A : ℝ)
    (W : Path) (F : ℝ → ENNReal) :
    read (g::l) A T a W F =
      V g (a+W (g.time-A)) * read l g.time T (a+W (g.time-A)) (advance (g.time-A) W) F := by
  have he (t : ℝ) (ht : g.time ≤ t) :
      a+W (g.time-A)+advance (g.time-A) W (t-g.time) = a+W (t-A) := by
    simp only [advance,ContinuousMap.coe_mk,max_eq_left (sub_nonneg.mpr ht),
      show g.time-A+(t-g.time) = t-A by ring]
    ring
  have hobs : observe l (fun t => a+W (g.time-A)+advance (g.time-A) W (t-g.time)) =
      observe l (fun t => a+W (t-A)) := by
    have aux (p : List Test) (s : ℝ) (hs : g.time ≤ s) (hp : ordered p s T) :
        observe p (fun t => a+W (g.time-A)+advance (g.time-A) W (t-g.time)) =
        observe p (fun t => a+W (t-A)) := by
      induction p generalizing s with
      | nil => rfl
      | cons f p ih =>
        have ht := hs.trans hp.1.le
        rw [observe,observe,he _ ht,ih _ ht hp.2]
    exact aux l _ le_rfl hl
  rw [read,read,observe,he T (ordered_lt hl).le,hobs,ENNReal.ofReal_mul (g.range _).1,
    mul_assoc,V]


theorem advance_integral (hz : 0 < z) (a : ℝ) {F : ℝ → Path → ENNReal}
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ W : Path, F (a+W z) (advance z W) ∂wiener) =
      ∫⁻ x, gaussian z a x * ∫⁻ W, F x W ∂wiener := by
  let U := fun p : ℝ × Path => F (a+p.1) p.2
  have hu : Measurable U := hf.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  rw [← normal_int hz a (Measurable.lintegral_prod_right hf)]
  exact ((past_future hz.le).lintegral_comp (f := U) hu.aemeasurable).trans
    (lintegral_prod U hu.aemeasurable)

theorem wiener_integral (hl : ordered l A T) (a : ℝ) {F : ℝ → ENNReal} (hf : Measurable F) :
    (∫⁻ W, read l A T a W F ∂wiener) = ∫⁻ b, G l A T a b * F b := by
  induction l generalizing A a with
  | nil =>
    have ht := sub_pos.mpr (show A < T from hl)
    have h : HasLaw (fun W : Path => W (T-A)) (gaussianReal 0 (T-A).toNNReal) wiener := by
      simpa only [Real.coe_toNNReal _ ht.le] using
        (wiener_brownian.toIsPreBrownianReal.hasLaw_eval (T-A).toNNReal)
    simp only [read,observe,ENNReal.ofReal_one,one_mul,G]
    exact (h.lintegral_comp (f := fun x => F (a+x)) (by fun_prop)).trans (normal_int ht a hf)
  | cons g l ih =>
    obtain ⟨hg,hl⟩ := hl
    simp_rw [read_advance hl]
    let U := fun x W => V g x * read l g.time T x W F
    have hu : Measurable (Function.uncurry U) := by unfold U;fun_prop
    rw [advance_integral (sub_pos.mpr hg) a hu]
    simp only [G]
    let J := fun x b => (V g x * (gaussian (g.time-A) a x * G l g.time T x b)) * F b
    trans ∫⁻ x, ∫⁻ b, J x b
    · refine lintegral_congr fun x => ?_
      unfold U J
      rw [lintegral_const_mul _ (by fun_prop),ih hl,
        ← lintegral_const_mul _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun b => by ring
    rw [lintegral_lintegral_swap (by unfold J gaussian phi;fun_prop)]
    refine lintegral_congr fun b => ?_
    unfold J
    rw [lintegral_mul_const _ (by unfold gaussian phi;fun_prop)]

end OracleCount.Penalised.Extreme.Fast.ScanGaussian
