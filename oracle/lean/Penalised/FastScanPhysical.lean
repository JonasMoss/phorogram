module
public import Penalised.FastScanTransfer
public import Penalised.FastScanObserved
public import Penalised.FastScanCount
import Mathlib.Tactic

/-! Rebuild the original iid observations on a window with prescribed
interior labels. The finite exterior measure includes the probability
of the label configuration. The motion pair, the counts and the realised
sample are defined on the same space. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanPhysical
open MeasureTheory ProbabilityTheory Filter Topology Set Real GeneralPilot HaarRisk
open ScanSlice ScanQuant ScanHungarian ScanTransfer ScanClock ScanPower
open OracleCount.Penalised.Local

variable {n : ℕ} {A : Finset (Fin n)} {G : ScanClock.Weight} {f : ℝ → ℝ}
  {y z p h τ f₀ C c σ : ℝ} {P : Measure (Input A.card)}

abbrev Space (A : Finset (Fin n)) := Outside A × Input A.card

def obs (A : Finset (Fin n)) (f : ℝ → ℝ) (y p : ℝ) (ω : Space A) :=
  ScanCount.Y A f y p ω.1 (sample ω.2)

def dummy (A : Finset (Fin n)) (f : ℝ → ℝ) (y p : ℝ) (X : Outside A) :=
  ScanCount.Y A f y p X (fun _ => 0)

abbrev window (f : ℝ → ℝ) (y z : ℝ) (A : Finset (Fin n)) :=
  exterior (densLaw f) (Ico y z) A

structure Location (f : ℝ → ℝ) (y z h τ p : ℝ) (G : ScanClock.Weight) : Prop where
  dens : H1Density f
  start : 0 ≤ y
  ends : y ≤ z
  stop : z ≤ 1
  pos : 0 < p
  scale : 0 < h
  mass : p = prim (ext f) z - prim (ext f) y
  mem : ∀ t ∈ Icc 0 τ, y+h*t ∈ Icc y z
  clock : ∀ t ∈ Icc 0 τ, time G t = (prim (ext f) (y+h*t) - prim (ext f) y) / p

theorem observables (loc : Location f y z h τ p G) (he : Experiment G τ C c P) :
    MeasurePreserving (obs A f y p) ((window f y z A).prod P)
      ((iidLaw (densLaw f) n).restrict (slice (Ico y z) A)) := by
  have := loc.dens.prob
  have := he.prob
  exact (join_law A (quant_meas f y p)
    (tile_law loc.dens loc.start loc.ends loc.stop loc.pos loc.mass)).comp
      ((MeasurePreserving.id (window f y z A)).prod he.uniform)

theorem motion (ν : Measure (Outside A)) [IsFiniteMeasure ν] (he : Experiment G τ C c P)
    {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (fun ω : Space A => (ω.1,pair ha τ ω.2)) (ν.prod P)
      (ν.prod (wiener.prod wiener)) := by
  have := he.prob
  exact (MeasurePreserving.id ν).prod (pair_law he ha)

theorem uni (n : ℕ) : ∀ᵐ U ∂iidLaw uniformTime n, ∀ i, U i ∈ Ico (0:ℝ) 1 := by
  have h : ∀ᵐ x ∂uniformTime, x ∈ Ico (0:ℝ) 1 := by
    rw [uniformTime,← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ico
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => uniformTime) i).quasiMeasurePreserving.ae h

theorem outside (loc : Location f y z h τ p G) (he : Experiment G τ C c P) :
    ∀ᵐ ω ∂(window f y z A).prod P, ∀ x, x ≤ y ∨ z ≤ x →
      leftCDF (obs A f y p ω) x = leftCDF (dummy A f y p ω.1) x := by
  have := loc.dens.prob
  have := he.prob
  have hs := he.uniform.quasiMeasurePreserving.ae (uni A.card)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with ω hω x hx
  exact ScanCount.outside_eq loc.dens loc.start loc.ends loc.stop loc.pos loc.mass _
    hω (fun _ => ⟨le_rfl,zero_lt_one⟩) hx

theorem realised (loc : Location f y z h τ p G) (he : Experiment G τ C c P)
    (hA : 0 < A.card) (hf : 0 < f₀) (hσ : |σ| = 1) :
    ∀ᵐ ω ∂(window f y z A).prod P,
      Fit G τ σ (n*h*f₀) (n*p) ω.2 (observed (obs A f y p ω) f₀ σ y h) := by
  have := loc.dens.prob
  have := he.prob
  have hs := he.uniform.quasiMeasurePreserving.ae (uni A.card)
  have hn : 0 < n := hA.trans_le (by simpa using A.card_le_univ)
  have hh := loc.scale
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hs.and he.approx),
    Measure.quasiMeasurePreserving_fst.ae (outside_ae (μ := densLaw f) (measurableSet_Ico (a := y) (b := z)) A)]
    with ω hw hx
  refine ⟨by positivity,hσ,?_,hw.2⟩
  intro t ht
  have hi := ScanCount.count_eq loc.dens loc.start loc.stop loc.pos hA hx
    (fun i => (hw.1 i).1) (loc.mem t ht)
  rw [observed,mul_sub (n:ℝ),obs,hi,loc.clock _ ht]
  ring

end OracleCount.Penalised.Extreme.Fast.ScanPhysical
