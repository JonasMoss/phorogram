module
public import Penalised.FastSlopeBlockCompare
import Mathlib.Tactic

/-! A single probability-time Wiener driver and strict-left CDF envelope for all slope blocks. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockKmt
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare HaarRisk ScanHungarian
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}

def unitWeight : ScanClock.Weight where
  g _ := 1
  d _ := 0
  deriv x := hasDerivAt_const x _
  cont := continuous_const

theorem time_id (x : ℝ) : ScanClock.time unitWeight x = x := by
  simp [ScanClock.time,unitWeight]

theorem bridge_eq (x : ℝ) (B : Path) :
    integralBridge unitWeight 1 x B = B x-B 0-x*(B 1-B 0) := by
  rw [integralBridge,time_id]
  simp [ScanClock.Z,unitWeight]

def obs (f : ℝ → ℝ) (ω : Input n) := quantSample f (sample ω)
def driver (ω : Input n) := (paths ω).1

def Approx (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Path) (Z : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, |(n:ℝ)*(leftCDF X x - prim f x) -
    √(n:ℝ)*(B (prim f x)-B 0-prim f x*(B 1-B 0))| ≤ Z

structure Coupling (f : ℝ → ℝ) (C c : ℝ) (μ : Measure (Input n)) : Prop where
  prob : IsProbabilityMeasure μ
  law : MeasurePreserving (obs f) μ (ScanPooled.data f n)
  pair : MeasurePreserving paths μ ScanExchange.law
  approx : ∀ᵐ ω ∂μ, Approx (ext f) (obs f ω) (driver ω) (envelope ω)
  tail : ∀ x : ℝ, 0 ≤ x → μ.real {ω | C*log n + x < envelope ω} ≤ C * exp (-c*x)

theorem Coupling.motion {C c : ℝ} {μ : Measure (Input n)} (k : Coupling f C c μ) :
    MeasurePreserving driver μ wiener := measurePreserving_fst.comp k.pair

theorem exists_coupling :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {f : ℝ → ℝ}, H1Density f →
      ∀ n : ℕ, 0 < n → ∃ μ : Measure (Input n), Coupling f C c μ := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_experiment
  refine ⟨C,c,hC,hc,?_⟩
  intro f hf n hn
  obtain ⟨μ,k⟩ := h unitWeight 1 zero_lt_one (time_id 1) n hn
  refine ⟨μ,k.prob,(quantSample_law hf n).comp k.uniform,k.raw,?_,k.tail⟩
  filter_upwards [k.approx,k.uniform.quasiMeasurePreserving.ae (uniformTime_mem n)]
    with ω hw hu x hx
  have ht : prim (ext f) x ∈ Icc (0:ℝ) 1 :=
    ⟨prim_zero.symm.trans_le (hf.dens.mono hx.1),(hf.dens.mono hx.2).trans_eq hf.dens.prim_one⟩
  rw [obs,quantSample_left hf hu hx]
  simpa only [time_id,bridge_eq,driver] using hw _ ht

theorem Approx.interval (k : Approx f X B Z) {l t : ℝ}
    (hl : 0 ≤ l) (h : l ≤ t) (ht : t ≤ 1) :
    |(n:ℝ)*massErr f X l t - √(n:ℝ)*
      (B (prim f t)-B (prim f l)-(prim f t-prim f l)*(B 1-B 0))| ≤ 2*Z := by
  rw [massErr,sampleMass_eq _ h,two_mul]
  refine le_trans (le_of_eq ?_) ((abs_sub ..).trans
    (add_le_add (k t ⟨hl.trans h,ht⟩) (k l ⟨hl,h.trans ht⟩)))
  congr 1
  ring

end OracleCount.Penalised.Extreme.Fast.SlopeBlockKmt
