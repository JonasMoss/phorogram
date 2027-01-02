module
public import Penalised.FastScanGaussian
public import Penalised.FastScanExtend
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! The three marks are terminal height, minimum level, and time.
Independent triples of Wiener paths supply the two radial bridges. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanRebuild
open MeasureTheory ProbabilityTheory Filter Topology Set Real ScanFDD ScanBarrier ScanChain
open ScanMix ScanJoin ScanGaussian ScanBessel OracleCount.Penalised.Local

abbrev Mark := ℝ × ℝ × ℝ
abbrev Draw := Mark × ScanPin.Pair

def weight (T a : ℝ) (p : Mark) := joint T a p.1 p.2.1 p.2.2
def marks (T a : ℝ) : Measure Mark :=
  (volume.prod (volume.prod (volume.restrict (Ioo 0 T)))).withDensity (weight T a)

def experiment (T a : ℝ) : Measure Draw := (marks T a).prod pairLaw

def result (T a : ℝ) (p : Draw) : Path := path T a p.1.1 p.1.2.1 p.1.2.2 p.2

theorem result_meas (T a : ℝ) : Measurable (result T a) :=
  measurable_path measurable_const measurable_const (by fun_prop : Measurable (fun p : Draw => p.1.1))
    (by fun_prop : Measurable (fun p : Draw => p.1.2.1))
    (by fun_prop : Measurable (fun p : Draw => p.1.2.2)) measurable_snd

theorem weight_meas (T a : ℝ) : Measurable (weight T a) := by
  unfold weight joint
  fun_prop

theorem marks_integral (T a : ℝ) {F : Mark → ENNReal} (hf : Measurable F) :
    (∫⁻ p, F p ∂marks T a) =
      ∫⁻ b, ∫⁻ m, ∫⁻ z in Ioo 0 T, joint T a b m z * F (b,m,z) := by
  rw [marks,lintegral_withDensity_eq_lintegral_mul _ (weight_meas T a) hf,
    lintegral_prod _ ((weight_meas T a).mul hf).aemeasurable]
  refine lintegral_congr fun b => ?_
  exact lintegral_prod _ ((((weight_meas T a).mul hf).comp
    (measurable_prodMk_left (x := b))).aemeasurable)

theorem support (T a : ℝ) :
    ∀ᵐ p ∂marks T a, p.2.2 ∈ Ioo 0 T ∧ p.2.1 < a ∧ p.2.1 < p.1 := by
  rw [marks,ae_withDensity_iff (weight_meas T a)]
  have hz : ∀ᵐ p : Mark ∂volume.prod (volume.prod (volume.restrict (Ioo 0 T))),
      p.2.2 ∈ Ioo 0 T := by
    rw [Measure.ae_prod_iff_ae_ae (by exact (measurable_snd.snd measurableSet_Ioo))]
    filter_upwards with b
    rw [Measure.ae_prod_iff_ae_ae (by exact (measurable_snd measurableSet_Ioo))]
    exact Eventually.of_forall fun m => ae_restrict_mem measurableSet_Ioo
  filter_upwards [hz] with p hp h
  refine ⟨hp,?_,?_⟩
  all_goals by_contra hn; simp [weight,joint,ScanBarrier.H,hn] at h

theorem experiment_integral (T a : ℝ) {F : Draw → ENNReal} (hf : Measurable F) :
    (∫⁻ p, F p ∂experiment T a) = ∫⁻ b, ∫⁻ m, ∫⁻ z in Ioo 0 T,
      joint T a b m z * ∫⁻ X, F ((b,m,z),X) ∂pairLaw := by
  rw [experiment,lintegral_prod _ hf.aemeasurable,marks_integral T a hf.lintegral_prod_right']


variable {T : ℝ} {l : List Test}

theorem observations (hl : ordered l 0 T) (a : ℝ) :
    (∫⁻ p, ENNReal.ofReal (observe l (result T a p)) ∂experiment T a) =
      ∫⁻ W : Path, ENNReal.ofReal (observe l (fun t => a+W t)) ∂wiener := by
  have hm : Measurable (fun p => ENNReal.ofReal (observe l (result T a p))) :=
    (observe_meas (p := fun p t => result T a p t)
      (ContinuousMap.measurable_iff_eval.mp (result_meas T a)) l).ennreal_ofReal
  rw [experiment_integral T a hm]
  change (∫⁻ b, ∫⁻ m, ∫⁻ z in Ioo 0 T, joint T a b m z *
      ∫⁻ X, ENNReal.ofReal (observe l (path T a b m z X)) ∂pairLaw) = _
  simp_rw [reconstructed_density hl]
  simpa only [ScanGaussian.read,sub_zero,mul_one] using
    (wiener_integral hl a (F := fun _ => 1) measurable_const).symm

theorem experiment_probability (ht : 0 < T) (a : ℝ) :
    IsProbabilityMeasure (experiment T a) := by
  constructor
  simpa only [observe,ENNReal.ofReal_one,lintegral_one,measure_univ] using
    (observations (l := []) (T := T) ht a)

theorem marks_probability (ht : 0 < T) (a : ℝ) :
    IsProbabilityMeasure (marks T a) := by
  have hp := (experiment_probability ht a).measure_univ
  constructor
  rw [← lintegral_one,marks_integral T a measurable_const]
  rw [← lintegral_one,experiment_integral T a measurable_const] at hp
  simpa using hp

theorem unmarked (hl : ordered l 0 T) :
    (∫⁻ p, ENNReal.ofReal (observe l p) ∂(experiment T 0).map (result T 0)) =
      ∫⁻ W, ENNReal.ofReal (observe l W) ∂wiener := by
  have h := (observe_meas (p := fun p : Path => fun t => p t)
    (fun t => ContinuousMap.measurable_eval _) l).ennreal_ofReal
  rw [lintegral_map h (result_meas T 0)]
  simpa only [zero_add] using observations hl 0


def segment (T : ℝ) : Draw → ScanExtend.Segment T :=
  ScanExtend.restrict T ∘ result T 0

theorem segment_meas (T : ℝ) : Measurable (segment T) :=
  (ScanExtend.restrict_meas T).comp (result_meas T 0)

theorem segment_law (ht : 0 < T) :
    MeasurePreserving (segment T) (experiment T 0) (wiener.map (ScanExtend.restrict T)) := by
  have := experiment_probability ht 0
  have : IsProbabilityMeasure ((experiment T 0).map (result T 0)) :=
    ⟨by rw [Measure.map_apply (result_meas T 0) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨segment_meas T,?_⟩
  rw [segment,← Measure.map_map (ScanExtend.restrict_meas T) (result_meas T 0)]
  exact ScanExtend.path_law ht fun _ h => unmarked h

theorem draw_support (T a : ℝ) :
    ∀ᵐ p ∂experiment T a,
      p.1.2.2 ∈ Ioo 0 T ∧ p.1.2.1 < a ∧ p.1.2.1 < p.1.1 :=
  Measure.quasiMeasurePreserving_fst.ae (support T a)

end OracleCount.Penalised.Extreme.Fast.ScanRebuild
