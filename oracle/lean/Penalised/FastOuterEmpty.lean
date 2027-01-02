module
public import Penalised.FastScanActual
public import Penalised.FastShapeSwap
public import Penalised.FastOuterTable
import Mathlib.Tactic

/-! Approximation of the empty insertion on the closed tile. Both long
bins end at the same cut, so this test only needs cumulative count control.
It uses the same event and score allowance as the marked interior tests. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterEmpty
open MeasureTheory Filter Topology Real Set ScanPower ScanBlocks
open OracleCount.Penalised.Local

variable {n : ℕ} {X : Fin n → ℝ} {W : Path} {tab : ScanWinShift.Table}
  {α z v σ y h A B a L j r τ Z e δ ρ ε M t : ℝ}

/-- A pointwise estimate at every cut of the closed tile. The envelope
controls both observed long increments. No estimate on a short increment
or right margin in addition to the long floor is needed. -/
theorem approx (hn : 0 < n) (ha : 0 ≤ α) (hv : 0 < v) (hσ : |σ| = 1)
    (hh : 0 < h) (hρ : ρ ∈ Icc 0 (1/2:ℝ)) (hr : 0 < r) (hq : width L ≤ r)
    (hA : A+r ≤ 0) (hB : τ+r ≤ B)
    (hZ : 0 ≤ Z) (hcount : Z ≤ ρ * √((n:ℝ)*(h*width L)*v))
    (hsize : 2*M ≤ Z*√r)
    (henv : ∀ t ∈ Icc A B, |observed X v σ y h t| ≤ M)
    (hc : ∀ t ∈ Icc 0 τ,
      |observed X v σ y h t - (a*√L*t^2/2 + W t + j*t)| ≤ e)
    (he : 3 * ScanPower.budget α z ρ Z (ScanObserved.tolerance L r Z e δ) ≤ ε)
    (cost : ℝ) (hτ : tab.τ = τ) (hg : tab.g = a*√L) (hj : j = (tab.ξ-W τ)/τ)
    (ht : t ∈ Icc 0 τ) :
    |cost + ShapeSwap.value α z v X (y+h*A) (y+h*B) (y+h*t) (y+h*t) -
      ScanWinShift.value tab W t (ScanObserved.anchor X α z v σ y h A B a L cost)| ≤ ε := by
  let Y := observed X v σ y h
  let u : ScanTest.Time τ := ⟨t,ht⟩
  have ht' : 0 + u.val = t := zero_add _
  have hl : r ≤ t-A := by linarith only [hA,ht.1]
  have hu : r ≤ B-t := by linarith only [hB,ht.2]
  have h₁ := sub_nonneg.mp (hr.le.trans hl)
  have h₂ := sub_nonneg.mp (hr.le.trans hu)
  have hAB := h₁.trans h₂
  have hx := henv t ⟨h₁,h₂⟩
  have hdev : |ScanObserved.deviation Y a L t - (W t + j*t)| ≤ e := by
    unfold ScanObserved.deviation
    convert hc t ht using 2
    dsimp only [Y]
    ring
  have hleft : |ScanObserved.standardized Y A t -
      ScanObserved.left Y W A 0 a L j u| ≤ e/√r := by
    rw [← ht']
    exact ScanObserved.left_error hr (ht'.symm ▸ hl) (by rw [ht']; exact hdev)
  have hright : |ScanObserved.standardized Y t B -
      ScanObserved.right Y W B 0 a L j u| ≤ e/√r := by
    rw [← ht']
    exact ScanObserved.right_error hr (by rw [ht']; exact hu) (by rw [ht']; exact hdev)
  have htol := ScanObserved.long_tol L r e δ hZ
  have hq' : 0 < width L := exp_pos _
  have hL := ScanObserved.accurate hn hv hσ hh hρ.1 hq' (hq.trans hl) hcount
    (ScanObserved.long_bound hr hZ hsize (henv A (left_mem_Icc.mpr hAB)) hx hl)
    (hleft.trans htol)
  have hR := ScanObserved.accurate hn hv hσ hh hρ.1 hq' (hq.trans hu) hcount
    (ScanObserved.long_bound hr hZ hsize hx (henv B (right_mem_Icc.mpr hAB)) hu)
    (hright.trans htol)
  have hproxy := ScanObserved.proxy_value X W α z v σ y h cost
    (by linarith only [hr,hA] : A ≤ 0) (by linarith only [hr,hB] : 0+τ ≤ B)
    hg (show j = (tab.ξ-W tab.τ)/tab.τ by rw [hτ]; exact hj) u
  rw [ht'] at hproxy
  rw [← hproxy,ShapeSwap.value,ite_eq_left rfl,add_zero]
  have hs := affine_split α z v X hL.proper.le hR.proper.le
  have hll := abs_le.mp (replaced hn ha hv hρ.2 hL z)
  have hrr := abs_le.mp (replaced hn ha hv hρ.2 hR z)
  change |cost + (actual α z v X (y+h*A) (y+h*t) + actual α z v X (y+h*t) (y+h*B)) -
    (cost + affine α z v X (y+h*A) (y+h*B) - 2*z +
      (ScanObserved.left Y W A 0 a L j u ^ 2 + ScanObserved.right Y W B 0 a L j u ^ 2))| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [hs,hll.1,hll.2,hrr.1,hrr.2,he]

/-- A single deterministic statement for every admissible exterior.
The table can vary freely with the sample, provided the three parameters
used in its score have the specified values. -/
def Closed (X : Fin n → ℝ) (W : Path) (y h τ r R α z v σ a L ξ ε : ℝ) : Prop :=
  ∀ A B, -R ≤ A → B ≤ R → 0 ≤ y+h*A → y+h*B ≤ 1 → A+r ≤ 0 → τ+r ≤ B →
    ∀ cost (tab : ScanWinShift.Table), tab.τ = τ → tab.g = a*√L → tab.ξ = ξ →
      ∀ t ∈ Icc 0 τ,
        |cost + ShapeSwap.value α z v X (y+h*A) (y+h*B) (y+h*t) (y+h*t) -
          ScanWinShift.value tab W t (ScanObserved.anchor X α z v σ y h A B a L cost)| ≤ ε

/-- The endpoint constraints in an allowed frame supply the full
physical window and long floor for the comparison. -/
theorem Closed.toUniform {R ξ : ℝ} (hc : Closed X W y h τ r R α z v σ a L ξ ε)
    (hr : r ≤ ρ/2) (hR : 3*ρ ≤ R) (w : ℝ) :
    OuterTable.Uniform X w y h τ ρ α z v σ a L ξ ε W := by
  intro A B F hf
  obtain ⟨hl,_,hu⟩ := hf.frame.valid.1.proper _ hf.frame.span
  exact hc A B (by linarith only [hR,hf.left]) (hf.right.trans hR) hl hu
    ((add_le_add_right hr A).trans hf.before) ((add_le_add_right hr τ).trans hf.after)
    (OuterFrame.outside α z v X (y+h*A) (y+h*B) F)
    (OuterTable.full X w y h τ ρ α z v σ a L ξ) rfl rfl rfl

section Coupling
open GeneralPilot HaarRisk ScanPooled ScanHungarian ScanPhysical ScanTransfer ScanDensityClock
open ScanActual

variable {A : Finset (Fin n)} {f D : ℝ → ℝ} {P : Measure (Input A.card)}
  {b R β K w C c x : ℝ}

def Tests (s : ScanPooled.Setup f D y h τ σ C c L n) (A : Finset (Fin n)) (ω : Space A)
    (α r R x err : ℝ) : Prop :=
  let X := readout f y h τ A ω
  let f₀ := ext f y
  let p := ScanDensityClock.mass (ext f) y h τ
  let W := pair s.mesh τ ω.2
  let ξ := ScanTransfer.fluct A.card σ (n*h*f₀) (n*p)
  Closed X W.1 y h τ r R α (ScanBlocks.threshold L x 0) f₀ σ (|D y|/√f₀) L ξ err

theorem Tests.toUniform {s : ScanPooled.Setup f D y h τ σ C c L n} {ω : Space A}
    (ht : Tests s A ω α r R x ε) (hr : r ≤ ρ/2) (hR : 3*ρ ≤ R) (w : ℝ) :
    let X := readout f y h τ A ω
    let f₀ := ext f y
    let p := ScanDensityClock.mass (ext f) y h τ
    let W := pair s.mesh τ ω.2
    let ξ := ScanTransfer.fluct A.card σ (n*h*f₀) (n*p)
    OuterTable.Uniform X w y h τ ρ α (ScanBlocks.threshold L x 0)
      f₀ σ (|D y|/√f₀) L ξ ε W.1 :=
  Closed.toUniform ht hr hR w

/-- Empty and marked tests on exactly the same realization, including the
same mesh exchange, count correction, and exterior envelope. -/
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
    let err := ScanScoreRate.error n L h w x β α b r Z (ScanDominate.factor τ b M K)
    ScanActual.Tests s A ω α r R x err ∧ Tests s A ω α r R x err := by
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
  have hlevel := ScanControl.level ready.start s.sign sm.orient sm.lower sm.derivative
    sm.variation acc (on_success hw) fit
  refine ⟨ScanActual.at_sample k sm hb hm ha hr hl hscale hs hk hz hrel ready hw fit henv x,?_⟩
  unfold Tests
  intro X f₀ p W ξ l u hlo hup hl' hu' h₁ h₂ cost tab hτ hg hξ' t ht
  have hx := ScanLongEnvelope.interval ready.pos henv hlo hup hl' hu'
  exact approx (δ := ScanSpeed.allowance n L h w β (ScanDominate.factor τ b M K))
    ready.start ha (hb.trans_le h₀) s.sign ready.pos ready.height hr ready.small
    h₁ h₂ (by positivity) (ScanScoreRate.countFloor ready hb h₀)
    hsize hx hlevel le_rfl cost hτ hg (by rw [hξ']; rfl) ht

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
          ScanActual.Tests s A ω α r R (x i) (err i) ∧ Tests s A ω α r R (x i) (err i) := by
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

end Coupling
end OracleCount.Penalised.Extreme.Fast.OuterEmpty
