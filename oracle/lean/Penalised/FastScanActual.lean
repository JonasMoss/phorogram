module
public import Penalised.FastScanScoreRate
public import Penalised.FastScanCalibrate
public import Penalised.FastScanDominate
public import Penalised.FastScanLongEnvelope
import Mathlib.Tactic

/-! Simultaneous empirical score approximation for all interior
cells and all regular anchors on the same physical tile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanActual
open MeasureTheory Filter Topology Set Real GeneralPilot HaarRisk ScanPooled
open ScanHungarian ScanPhysical ScanTransfer ScanDensityClock ScanPower

variable {n : ℕ} {A : Finset (Fin n)} {f D : ℝ → ℝ} {P : Measure (Input A.card)}
  {b B M R β τ α r K Z y h w L σ C c x : ℝ}

/-- Uniform bounds on a fixed smooth piece and its enlargement. The
derivative oscillation is measured over the tile, in physical units. -/
structure Smooth (f D : ℝ → ℝ) (y h τ σ b B M R β : ℝ) : Prop where
  tile : Tile (ext f) D y h τ
  start : 0 ≤ y
  stop : y+h*τ ≤ 1
  sign : |σ| = 1
  orient : σ * D y = |D y|
  lower : ∀ t ∈ Icc y (y+h*τ), b ≤ ext f t
  upper : ∀ t ∈ Icc y (y+h*τ), ext f t ≤ B
  derivative : ∀ t ∈ Icc y (y+h*τ), |D t| ≤ M
  variation : ∀ t ∈ Icc y (y+h*τ), |D t-D y| ≤ M*h^β
  slopes : ∀ᵐ t : ℝ, t ∈ ScanLongEnvelope.window y h R → |deriv f t| ≤ M

def Tests (s : ScanPooled.Setup f D y h τ σ C c L n) (A : Finset (Fin n)) (ω : Space A)
    (α r R x err : ℝ) : Prop :=
  let X := readout f y h τ A ω
  let f₀ := ext f y
  let p := ScanDensityClock.mass (ext f) y h τ
  let W := pair s.mesh τ ω.2
  let j := ScanTransfer.slope s.mesh τ σ (n*h*f₀) (n*p) ω.2
  ∀ o T l u, 0 ≤ o → o+T+1/L^6 ≤ τ →
    -R ≤ l → u ≤ R → 0 ≤ y+h*l → y+h*u ≤ 1 →
    l+r ≤ o → o+T+1/L^6+r ≤ u → ∀ cost,
    ScanTest.Approx (ScanObserved.table X W.1 T α (ScanBlocks.threshold L x 0)
      f₀ σ y h l u o (|D y|/√f₀) j L cost) L x o err W.2

def amp (b B M R r : ℝ) := max 6 (2*ScanLongEnvelope.K b B M R / √r)
def coeff (τ b B M C c : ℝ) := max M (ScanCalibrate.cutoff τ b B C c)

theorem amp_ge (b B M R r : ℝ) : 6 ≤ amp b B M R r := le_max_left ..


theorem at_sample {s : ScanPooled.Setup f D y h τ σ C c L n} (k : Coupled s A P)
    (sm : Smooth f D y h τ σ b B M R β) (hb : 0 < b) (hm : 0 ≤ M)
    (ha : 0 ≤ α) (hr : 0 < r) (hl : L ≤ 4/3*log n)
    (hscale : L = n*h^3) (hs : h*M ≤ b)
    (hk : K = coeff τ b B M C c) (hz : Z = amp b B M R r)
    (hrel : ScanSpeed.relative n L h K ≤ 1)
    (ready : ScanScoreRate.Ready n L h w β b r Z (ScanDominate.factor τ b M K))
    {ω : Space A} (hw : ω ∉ miss s A)
    (fit : Fit (ScanDensityClock.weight s.tile σ) τ σ (n*h*ext f y)
      (n*ScanDensityClock.mass (ext f) y h τ) ω.2
      (observed (readout f y h τ A ω) (ext f y) σ y h))
    (henv : ∀ t ∈ Icc (-R) R, y+h*t ∈ Icc (0:ℝ) 1 →
      |observed (readout f y h τ A ω) (ext f y) σ y h t| ≤ ScanLongEnvelope.K b B M R * √L)
    (x : ℝ) :
    Tests s A ω α r R x (ScanScoreRate.error n L h w x β α b r Z
      (ScanDominate.factor τ b M K)) := by
  have hM : M ≤ K := hk.symm ▸ le_max_left ..
  have hK : ScanCalibrate.cutoff τ b B C c ≤ K := hk.symm ▸ le_max_right ..
  have h₀ := sm.lower y (left_mem_Icc.mpr
    (le_add_of_nonneg_right (mul_nonneg ready.pos.le sm.tile.length.le)))
  have hZ : 6 ≤ Z := hz.symm ▸ amp_ge ..
  have hZ' : 0 ≤ Z := by linarith
  obtain ⟨hct,hξ,he⟩ := ScanCalibrate.bounds s k hb sm.lower sm.upper hl hK
  have hv : M*h^β ∈ Icc 0 (K*h^β) :=
    ⟨mul_nonneg hm (rpow_nonneg ready.pos.le _),
      mul_le_mul_of_nonneg_right hM (rpow_nonneg ready.pos.le _)⟩
  have acc := ScanDominate.accuracy sm.tile.length hb hm (hm.trans hM)
    ready.start ready.level ready.pos ready.time h₀ hscale hs he hv hct le_rfl hrel hξ
    ready.cell (mul_le_mul_of_nonneg_right hZ (sqrt_nonneg L))
  have hsize : 2*(ScanLongEnvelope.K b B M R * √L) ≤ Z*√L*√r := by
    have hu : 2*ScanLongEnvelope.K b B M R / √r ≤ Z := by
      rw [hz]
      exact le_max_right ..
    rw [div_le_iff₀ (sqrt_pos.mpr hr)] at hu
    convert mul_le_mul_of_nonneg_right hu (sqrt_nonneg L) using 1 <;> ring
  unfold Tests
  intro X f₀ p W j o T l u ho ht hlo hup hl' hu' h₁ h₂ cost
  have hx := ScanLongEnvelope.interval ready.pos henv hlo hup hl' hu'
  have hc := ScanControl.control ready.start s.sign sm.orient sm.lower sm.derivative
    sm.variation acc (on_success hw) fit ho ht hr (by positivity) hsize hx
  exact ScanScoreRate.approx ready ha hb h₀ s.sign hr hZ' h₁ h₂ hc cost


/-- The constants and score allowance are independent of the tile, the
density within the given bounds, and the chosen label collection. E is
a single event on the original observations and is shared across slices.
The coupling failure is separate and has the bound Coupled.miss_le. -/
theorem uniform {N : ℕ → ℕ} {L H w x : ℕ → ℝ}
    (reg : ScanSampleRate.Regime atTop N L H w) (hβ : 0 < β)
    (hx : Tendsto (fun i => x i / L i) atTop (𝓝 0))
    (ht : 0 < τ) (hb : 0 < b) (hm : 0 ≤ M) (hR : 0 ≤ R)
    (ha : 0 ≤ α) (hr : 0 < r) (B : ℝ) :
    ∃ C c J : ℝ, 0 ≤ C ∧ 0 < c ∧ 1 ≤ J ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ {f D : ℝ → ℝ} {y σ : ℝ}, H1Density f →
      Smooth f D y (H i) τ σ b B M R β →
      ∃ (s : ScanPooled.Setup f D y (H i) τ σ C c (L i) (N i))
        (E : Set (Fin (N i) → ℝ)), MeasurableSet E ∧
        (data f (N i)).real E ≤ J/(L i)^6 ∧
        ∀ {A : Finset (Fin (N i))} {P : Measure (Input A.card)}, Coupled s A P →
        ∀ᵐ ω ∂joint f y (H i) τ A P,
          readout f y (H i) τ A ω ∉ E → ω ∉ miss s A →
          Tests s A ω α r R (x i) (err i) := by
  obtain ⟨C,c,hC,hc,hk⟩ := exists_uniformKMT
  obtain ⟨J,hJ,henv⟩ := ScanLongEnvelope.envelope
  let K := coeff τ b B M C c
  let Z := amp b B M R r
  let U := ScanDominate.factor τ b M K
  have hK : 0 ≤ K := hm.trans (le_max_left ..)
  have hZ : 0 ≤ Z := (by norm_num : (0:ℝ) ≤ 6).trans (amp_ge ..)
  have hU : 0 ≤ U := ScanDominate.factor_nonneg ht hb hm hK
  refine ⟨C,c,J,hC,hc,hJ,_,ScanScoreRate.zero reg hβ hx hU α b r Z,?_⟩
  have hrel := (ScanSpeed.relative_zero reg K).eventually (gt_mem_nhds zero_lt_one)
  have hsize := ((reg.h_zero).mul_const (ScanLongEnvelope.size B M R)).eventually
    (gt_mem_nhds (show (0:ℝ)*_ < 1/2 by rw [zero_mul]; norm_num))
  have hs := ((reg.h_zero).mul_const M).eventually
    (gt_mem_nhds (show (0:ℝ)*M < b by rwa [zero_mul]))
  filter_upwards [ScanScoreRate.ready reg hβ hr hZ b U,hrel,hsize,hs,
    ScanCalibrate.eventually_setup reg ht hb hk hC hc,reg.size.eventually (eventually_ge_atTop 2),
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one),reg.cube,reg.level_le]
    with i rd hrel' hsize' hs' hsetup hn hh heq hl f D y σ hf sm
  let s := hsetup hf sm.tile sm.start sm.stop sm.sign sm.lower
  have hy := left_mem_Icc.mpr
    (le_add_of_nonneg_right (a := y) (mul_nonneg rd.pos.le ht.le))
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨sm.start,hy.2.trans sm.stop⟩
  have hfy := ext_eq (f := f) hy'
  obtain ⟨E,hE,hbound,hobs⟩ := henv hf hn hy' rd.pos hh.le rd.level heq hb
    ((sm.lower y hy).trans_eq hfy) (hfy.symm.trans_le (sm.upper y hy)) hm hR sm.slopes hsize'.le
  refine ⟨s,E,hE,hbound,?_⟩
  intro A P k
  filter_upwards [k.realised,k.sample.quasiMeasurePreserving.ae (ae_restrict_of_ae hobs)]
    with ω hw hω hgood hmiss
  refine at_sample k sm hb hm ha hr hl heq.symm hs'.le (K := K) (Z := Z) rfl rfl
    hrel'.le rd hmiss hw.1 ?_ (x i)
  rw [hfy]
  exact hω hgood σ sm.sign

end OracleCount.Penalised.Extreme.Fast.ScanActual
