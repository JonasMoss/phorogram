module
public import Penalised.FastScanTransport
public import Penalised.FastScanClock
public import Penalised.FastScanExchange
import Mathlib.Tactic

/-! An empirical coupling to the bridge of a deterministic Wiener integral.
The two motions after an arbitrary finite mesh exchange have exactly the
product Wiener law. The count envelope uses the original integral. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanHungarian
open MeasureTheory ProbabilityTheory Filter Topology Set Real HaarRisk GeneralPilot
open ScanClock ScanTransport ScanExchange OracleCount.Penalised.Local
open scoped NNReal

variable (G : ScanClock.Weight) {τ : ℝ}

def integralBridge (τ : ℝ) (t : ℝ) (W : Path) :=
  Z G W t - time G t * Z G W τ

def reference (t : ℝ) (W : Path) := W (time G t) - time G t * W 1

theorem clock_maps (h : time G τ = 1) : MapsTo (time G) (Icc 0 τ) (Icc 0 1) :=
  fun _ ht => ⟨time_nonneg G ht.1, (time_mono G ht.2).trans_eq h⟩

theorem std (h : time G τ = 1) : ScanTransport.Bridge wiener (time G) τ (reference G) := by
  let W := fun t : ℝ≥0 => fun p : Path => p t
  have hw : IsPreBrownianReal W wiener := wiener_brownian.toIsPreBrownianReal
  have he (t : ℝ) (ht : t ∈ Icc 0 τ) : reference G t = rawBridge W (time G t) := by
    ext p
    simp only [reference,rawBridge,W,clamp_of_mem (clock_maps G h ht),NNReal.coe_one]
  refine ⟨?_,fun t _ => ?_,fun t ht => ?_,fun t ht s hs => ?_⟩
  · exact ((rawBridge_gaussian hw).comp_right (fun t : Icc (0:ℝ) τ => time G t)).congr
      (fun t => Eventually.of_forall fun p => congrFun (he _ t.property).symm p)
  · unfold reference
    fun_prop
  · rw [he t ht]
    exact rawBridge_mean hw _
  · rw [he t ht,he s hs]
    exact rawBridge_cov hw (clock_maps G h ht) (clock_maps G h hs)

theorem same (ht : 0 < τ) (h : time G τ = 1) :
    wiener.map (fun W (t : Icc (0:ℝ) τ) => integralBridge G τ t W) =
      wiener.map (fun W (t : Icc (0:ℝ) τ) => reference G t W) := by
  let last : Icc (0:ℝ) τ := ⟨τ,ht.le,le_rfl⟩
  let f := fun p : ScanExtend.Segment τ => fun t : Icc (0:ℝ) τ => p t - time G t * p last
  have hf : Measurable f := Measurable.of_eval fun _ =>
    (ContinuousMap.measurable_eval _).sub ((ContinuousMap.measurable_eval _).const_mul _)
  have e := congrArg (Measure.map f) (time_change G ht)
  rw [Measure.map_map hf ((ScanExtend.restrict_meas τ).comp (Z_meas G)),
    Measure.map_map hf ((ScanExtend.restrict_meas τ).comp (run_meas G))] at e
  refine e.trans (congrArg (fun u => wiener.map u) ?_)
  funext W t
  change W (time G t) - time G t * W (time G τ) = _
  rw [h]
  rfl

abbrev Input (n : ℕ) := (Path × (Fin n → ℝ) × ℝ) × Path

variable {n : ℕ}

def paths (u : Input n) := (u.1.1,u.2)
def sample (u : Input n) := u.1.2.1
def envelope (u : Input n) := u.1.2.2

/-- A single coupling works for every deterministic mesh. The Gaussian
pair in the approximation is read before the exchange. Its two coordinates
after the exchange drive the long and short comparisons respectively. -/
structure Experiment (τ C c : ℝ) (P : Measure (Input n)) : Prop where
  prob : IsProbabilityMeasure P
  uniform : MeasurePreserving sample P (iidLaw uniformTime n)
  raw : MeasurePreserving paths P ScanExchange.law
  motions : ∀ s, MeasurePreserving (exchange s ∘ paths) P ScanExchange.law
  approx : ∀ᵐ u ∂P, ∀ t ∈ Icc (0:ℝ) τ,
    |(n:ℝ)*(leftCDF (sample u) (time G t)-time G t) -
      √(n:ℝ)*integralBridge G τ t (paths u).1| ≤ envelope u
  tail : ∀ x : ℝ, 0 ≤ x →
    P.real {u | C*log n + x < envelope u} ≤ C * exp (-c*x)

theorem construct {C c : ℝ} (hk : UniformKMT C c)
    (ht : 0 < τ) (h : time G τ = 1) (hn : 0 < n) :
    ∃ P : Measure (Input n), Experiment G τ C c P := by
  have hbm (t : ℝ) (_ : t ∈ Icc 0 τ) : Measurable (integralBridge G τ t) :=
    ((ContinuousMap.measurable_eval t).comp (Z_meas G)).sub
      (((ContinuousMap.measurable_eval τ).comp (Z_meas G)).const_mul _)
  have hbc : ∀ᵐ W ∂wiener, ContinuousOn (fun t => integralBridge G τ t W) (Icc 0 τ) :=
    ae_of_all _ fun W => ((Z G W).continuous.sub ((time_cont G).mul continuous_const)).continuousOn
  obtain ⟨Q,hQ,hraw,hu,ha,hb⟩ := kmt hk hn (clock_maps G h) (time_cont G).continuousOn
    ((time_mono G).monotoneOn _) (std G h) hbm hbc (same G ht h)
  have hf : MeasurePreserving Prod.fst (Q.prod wiener) Q := measurePreserving_fst
  have hp : MeasurePreserving paths (Q.prod wiener) ScanExchange.law := hraw.prod (MeasurePreserving.id _)
  refine ⟨Q.prod wiener,inferInstance,hu.comp hf,hp,
    fun s => (exchange_law s).comp hp,hf.quasiMeasurePreserving.ae ha,?_⟩
  intro x hx
  have he : MeasurableSet {u : Path × (Fin n → ℝ) × ℝ | C*log n + x < u.2.2} :=
    measurableSet_lt measurable_const measurable_snd.snd
  exact (hf.measureReal_preimage he.nullMeasurableSet).trans_le (hb _ hx)

theorem exists_experiment : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ G : ScanClock.Weight, ∀ τ, 0 < τ → time G τ = 1 →
    ∀ n : ℕ, 0 < n → ∃ P : Measure (Input n), Experiment G τ C c P := by
  obtain ⟨C,c,hC,hc,hk⟩ := exists_uniformKMT
  exact ⟨C,c,hC,hc,fun G _ ht h _ hn => construct G hk ht h hn⟩

end OracleCount.Penalised.Extreme.Fast.ScanHungarian
