module
public import Penalised.FastScanMinimum
public import Penalised.FastScanCore
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Conditional scan on a Wiener cell with an independent scan process.
The cell starts at absolute time o. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCell
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open ScanBlocks ScanPin ScanBessel ScanRebuild ScanMinimum ScanRescale
open ScanExtend OracleCount.Penalised.Local

def event (T L x o c B : ℝ) : Set (Mark × Segment T × Path) :=
  {p | ∃ t : Icc (0:ℝ) T, L*t.val ∈ Icc B (L*T-B) ∧
    ∃ d ∈ Icc (width L) (1/L^6),
    threshold L x (c * (√L * (p.2.1 t - p.1.2.1))) <
      (p.2.2 (o+t.val+d) - p.2.2 (o+t.val))^2/d}

theorem event_meas (T L x o c B : ℝ) : MeasurableSet (event T L x o c B) := by
  refine IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro p ⟨t,ht,d,hd,h⟩
  refine ⟨{p : Mark × Segment T × Path |
    threshold L x (c * (√L * (p.2.1 t - p.1.2.1))) <
      (p.2.2 (o+t.val+d) - p.2.2 (o+t.val))^2/d},fun p hp => ⟨t,ht,d,hd,hp⟩,
    isOpen_lt ?_ (by fun_prop),h⟩
  unfold threshold
  fun_prop

def raw {T : ℝ} (ht : 0 < T) (L x o c B : ℝ) : Set (Path × Path) :=
  (fun p => (data ht p.1, ScanExtend.restrict T p.1, p.2)) ⁻¹' event T L x o c B

def given (T L x o c B : ℝ) (p : Mark) : Set (Pair × Path) :=
  (fun q => (p, segment T (p,q.1), q.2)) ⁻¹' event T L x o c B

def mass (T L x o c B : ℝ) (p : Mark) := ScanTrim.law2 (given T L x o c B p)

theorem given_meas (T L x o c B : ℝ) (p : Mark) : MeasurableSet (given T L x o c B p) :=
  (measurable_const.prodMk (((segment_meas T).comp
    (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)) (event_meas ..)

theorem raw_meas {T : ℝ} (ht : 0 < T) (L x o c B : ℝ) : MeasurableSet (raw ht L x o c B) :=
  (((data_meas ht).comp measurable_fst).prodMk
    (((restrict_meas T).comp measurable_fst).prodMk measurable_snd)) (event_meas ..)

variable {L T B : ℝ} {p : Mark}

theorem given_eq (hL : 0 < L) (hb : 0 ≤ B) (hz : p.2.2 ∈ Icc 0 T) (x o c : ℝ) :
    given T L x o c B p = Prod.map (scalePair L) id ⁻¹'
      ScanCore.hits L x (o+p.2.2) c (L*p.2.2) (L*(T-p.2.2))
        (scaledEnds L 0 p.1 p.2.1) B := by
  let z := p.2.2
  have hv (X : Pair) (t : Icc (0:ℝ) T) :
      c * (√L * (segment T (p,X) t - p.2.1)) =
      bridges 0 c (L*z) (L*(T-z)) (scaledEnds L 0 p.1 p.2.1)
        (scalePair L X) (L*(t.val-z)) := by
    have h := (rescale hL hz 0 p.1 p.2.1 0 c X t.val).symm
    rw [zero_add] at h
    exact h
  ext q
  simp only [given,event,mem_preimage,mem_ofPred_eq,Prod.map,ScanCore.hits,id_eq]
  constructor
  · rintro ⟨t,ht,d,hd,he⟩
    refine ⟨L*(t.val-z),?_,d,hd,?_⟩
    · unfold z
      constructor <;> linarith [ht.1,ht.2]
    have heq : o+p.2.2+L*(t.val-z)/L = o+t.val := by
      rw [mul_div_cancel_left₀ _ hL.ne']
      unfold z
      ring
    rw [heq,← hv]
    exact he
  rintro ⟨u,hu,d,hd,he⟩
  have ht : L*(p.2.2+u/L) ∈ Icc B (L*T-B) := by
    rw [mul_add,mul_div_cancel₀ _ hL.ne']
    constructor <;> linarith [hu.1,hu.2]
  let t : Icc (0:ℝ) T := ⟨p.2.2+u/L,nonneg_of_mul_nonneg_right (hb.trans ht.1) hL,
    le_of_mul_le_mul_left (ht.2.trans (sub_le_self _ hb)) hL⟩
  refine ⟨t,ht,d,hd,?_⟩
  rw [hv,show L*(t.val-z) = u by simp [t,z,mul_div_cancel₀ _ hL.ne'],
    show o+t.val = o+p.2.2+u/L by simp [t,add_assoc]]
  exact he


theorem mass_eq (hL : 0 < L) (hb : 0 ≤ B) (hz : p.2.2 ∈ Icc 0 T) (x o c : ℝ) :
    (mass T L x o c B p).toReal =
      ScanCore.prob L x (o+p.2.2) c (L*p.2.2) (L*(T-p.2.2))
        (scaledEnds L 0 p.1 p.2.1) B := by
  have h := (scalePair_law hL).prod (MeasurePreserving.id wiener)
  rw [mass,given_eq hL hb hz,h.measure_preimage (ScanCore.hits_meas ..).nullMeasurableSet]
  rfl

theorem mass_meas (T L x o c B : ℝ) : Measurable (mass T L x o c B) := by
  have he : MeasurableSet {q : Mark × Pair × Path |
      (q.1,segment T (q.1,q.2.1),q.2.2) ∈ event T L x o c B} :=
    (measurable_fst.prodMk (((segment_meas T).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)) (event_meas ..)
  exact measurable_measure_prodMk_left (ν := ScanTrim.law2) he

theorem raw_prob (ht : 0 < T) (L x o c B : ℝ) :
    wiener.prod wiener (raw ht L x o c B) =
      ∫⁻ p, mass T L x o c B p ∂marks T 0 := by
  let F := fun p (w : Segment T) => wiener {Y | (p,w,Y) ∈ event T L x o c B}
  have hf : Measurable (Function.uncurry F) := by
    have he : MeasurableSet {q : (Mark × Segment T) × Path |
        (q.1.1,q.1.2,q.2) ∈ event T L x o c B} :=
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) (event_meas ..)
    exact measurable_measure_prodMk_left (ν := wiener) he
  rw [Measure.prod_apply (raw_meas ..)]
  refine (disintegrate ht hf).trans ?_
  exact lintegral_congr fun p => (Measure.prod_apply (given_meas T L x o c B p)).symm

end OracleCount.Penalised.Extreme.Fast.ScanCell
