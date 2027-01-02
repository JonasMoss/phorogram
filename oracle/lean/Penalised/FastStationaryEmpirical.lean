module
public import Penalised.FastScanActual
import Mathlib.Tactic

/-! Empirical scan approximation on a fixed observation tile, with growing anchor distances. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryEmpirical
open MeasureTheory Filter Topology Set Real GeneralPilot HaarRisk ScanPooled
open ScanHungarian ScanPhysical ScanTransfer ScanDensityClock ScanPower ScanActual

variable {n : ℕ} {A : Finset (Fin n)} {f D : ℝ → ℝ} {P : Measure (Input A.card)}
  {b B M R β τ α r K Z y h w L σ C c x m d U : ℝ}

/-- Local derivative bound m is allowed to vary with the enlargement d.
The power d^(3/2) is the one in the nominal long-bin equation. -/
theorem envelope_scale (hb : 0 < b) (hm : 0 ≤ m) (hR : 0 ≤ R)
    (hd : 1 ≤ d) (hu : m*d*√d ≤ U) (B : ℝ) :
    ScanLongEnvelope.size B m (R*d) ≤ ScanLongEnvelope.size B U R * d ∧
    ScanLongEnvelope.K b B m (R*d) ≤ ScanLongEnvelope.K b B U R * √d := by
  have hp := zero_lt_one.trans_le hd
  have hs : 1 ≤ √d := by simpa using Real.sqrt_le_sqrt hd
  have h₁ : m*d ≤ U := (le_mul_of_one_le_right (by positivity) hs).trans hu
  have ha : ScanLongEnvelope.size B m (R*d) ≤ ScanLongEnvelope.size B U R * d := by
    unfold ScanLongEnvelope.size
    calc
      _ = (2*R*(B+(m*d)*R))*d := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right h₁ hR)) (by positivity)) hp.le
  have hx : √(ScanLongEnvelope.size B m (R*d)+1) ≤ √(ScanLongEnvelope.size B U R+1)*√d := by
    rw [mul_comm _ (√d),← Real.sqrt_mul hp.le]
    apply Real.sqrt_le_sqrt
    linarith only [ha,hd]
  have hy : m*(R*d)^2 ≤ U*R^2*√d := by
    calc
      _ = m*d*√d*(R^2*√d) := by
        rw [show m*d*√d*(R^2*√d) = m*d*R^2*(√d)^2 by ring, Real.sq_sqrt hp.le]
        ring
      _ ≤ U*(R^2*√d) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by ring
  refine ⟨ha,?_⟩
  unfold ScanLongEnvelope.K
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [hy,hs,mul_le_mul_of_nonneg_right hx (sqrt_nonneg 12)]

theorem error_le {J : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hj : 0 ≤ J)
    (hz : 0 ≤ Z) (hr : 0 < r) (hd : 1 ≤ d) :
    ScanScoreRate.error n L h w x β α b (r*d) Z J ≤
      ScanScoreRate.error n L h w x β α b r Z J := by
  let a := ScanSpeed.allowance n L h w β J
  have ha : 0 ≤ a := ScanSpeed.allowance_nonneg hL hh hj β
  have hrd : √r ≤ √(r*d) := sqrt_le_sqrt (le_mul_of_one_le_right hr.le hd)
  have ht : ScanObserved.tolerance L (r*d) (Z*√L) a a ≤
      ScanObserved.tolerance L r (Z*√L) a a := by
    unfold ScanObserved.tolerance
    exact max_le_max le_rfl (add_le_add
      (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr hr) hrd)
      (div_le_div_of_nonneg_left ha (sqrt_pos.mpr hr) hrd))
  have hn : 0 ≤ ScanObserved.tolerance L (r*d) (Z*√L) a a :=
    ha.trans (le_max_left ..)
  simp only [ScanScoreRate.error, ScanPower.budget]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul ht (add_le_add le_rfl ht) (add_nonneg (by positivity) hn)
      (hn.trans ht))) (by norm_num)

theorem at_sample {s : ScanPooled.Setup f D y h τ σ C c L n} (k : Coupled s A P)
    (sm : Smooth f D y h τ σ b B M (R*d) β) (hb : 0 < b) (hm : 0 ≤ M)
    (ha : 0 ≤ α) (hr : 0 < r) (hl : L ≤ 4/3*log n)
    (hscale : L = n*h^3) (hs : h*M ≤ b)
    (hk : K = coeff τ b B M C c) (hz : 6 ≤ Z) (hZK : 2*U ≤ Z*√r)
    (hd : 1 ≤ d) (hJ : 0 ≤ ScanDominate.factor τ b M K)
    (hrel : ScanSpeed.relative n L h K ≤ 1)
    (ready : ScanScoreRate.Ready n L h w β b r Z (ScanDominate.factor τ b M K))
    {ω : Space A} (hw : ω ∉ miss s A)
    (fit : Fit (ScanDensityClock.weight s.tile σ) τ σ (n*h*ext f y)
      (n*ScanDensityClock.mass (ext f) y h τ) ω.2
      (observed (readout f y h τ A ω) (ext f y) σ y h))
    (henv : ∀ t ∈ Icc (-(R*d)) (R*d), y+h*t ∈ Icc (0:ℝ) 1 →
      |observed (readout f y h τ A ω) (ext f y) σ y h t| ≤ U * √d * √L)
    (x : ℝ) :
    Tests s A ω α (r*d) (R*d) x (ScanScoreRate.error n L h w x β α b r Z
      (ScanDominate.factor τ b M K)) := by
  have hM : M ≤ K := hk.symm ▸ le_max_left ..
  have hK : ScanCalibrate.cutoff τ b B C c ≤ K := hk.symm ▸ le_max_right ..
  have h₀ := sm.lower y (left_mem_Icc.mpr
    (le_add_of_nonneg_right (mul_nonneg ready.pos.le sm.tile.length.le)))
  have hZ := hz
  have hZ' : 0 ≤ Z := by linarith
  obtain ⟨hct,hξ,he⟩ := ScanCalibrate.bounds s k hb sm.lower sm.upper hl hK
  have hv : M*h^β ∈ Icc 0 (K*h^β) :=
    ⟨mul_nonneg hm (rpow_nonneg ready.pos.le _),
      mul_le_mul_of_nonneg_right hM (rpow_nonneg ready.pos.le _)⟩
  have acc := ScanDominate.accuracy sm.tile.length hb hm (hm.trans hM)
    ready.start ready.level ready.pos ready.time h₀ hscale hs he hv hct le_rfl hrel hξ
    ready.cell (mul_le_mul_of_nonneg_right hZ (sqrt_nonneg L))
  have hp := zero_lt_one.trans_le hd
  have hr' := mul_pos hr hp
  have hsize : 2*(U * √d * √L) ≤ Z*√L*√(r*d) := by
    rw [sqrt_mul hr.le]
    convert mul_le_mul_of_nonneg_right hZK
      (by positivity : 0 ≤ √d * √L) using 1 <;> ring
  have rd : ScanScoreRate.Ready n L h w β b (r*d) Z (ScanDominate.factor τ b M K) :=
    ⟨ready.start,ready.pos,ready.level,ready.time,
      ready.small.trans (le_mul_of_one_le_right hr.le hd),ready.height,ready.cell⟩
  unfold Tests
  intro X f₀ p W j o T l u ho ht hlo hup hl' hu' h₁ h₂ cost
  have hx := fun t (ht : t ∈ Icc l u) => henv t (Icc_subset_Icc hlo hup ht)
    ⟨hl'.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht.1 ready.pos.le) y),
      (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 ready.pos.le) y).trans hu'⟩
  have hc := ScanControl.control ready.start s.sign sm.orient sm.lower sm.derivative
    sm.variation acc (on_success hw) fit ho ht hr' (by positivity) hsize hx
  have happrox := ScanScoreRate.approx (x:=x) rd ha hb h₀ s.sign hr' hZ' h₁ h₂ hc cost
  have htol := error_le (n:=n) (x:=x) (β:=β) (α:=α) (b:=b) (w:=w)
    (zero_le_one.trans ready.level) ready.pos.le hJ hZ' hr hd
  exact ⟨fun t => (happrox.empty t).trans htol,
    fun t d' hd' => (happrox.marked t d' hd').trans htol⟩

/-- A single deterministic error sequence for every anchor scale d between
one and L. The probability statement and the coupling are per tile and scale.
The same event controls all pairs of eligible anchors on that tile. -/
theorem uniform {N : ℕ → ℕ} {L H w x : ℕ → ℝ}
    (reg : ScanSampleRate.Regime atTop N L H w) (hβ : 0 < β)
    (hx : Tendsto (fun i => x i / L i) atTop (𝓝 0))
    (ht : 0 < τ) (hb : 0 < b) (hm : 0 ≤ M) (hR : 0 ≤ R)
    (ha : 0 ≤ α) (hr : 0 < r) (hB : 0 ≤ B) (hu : 0 ≤ U) :
    ∃ C c J : ℝ, 0 ≤ C ∧ 0 < c ∧ 1 ≤ J ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ {f D : ℝ → ℝ} {y σ d m : ℝ}, H1Density f →
      1 ≤ d → d ≤ L i → 0 ≤ m → m*d*√d ≤ U →
      Smooth f D y (H i) τ σ b B M (R*d) β →
      (∀ᵐ t : ℝ, t ∈ ScanLongEnvelope.window y (H i) (R*d) → |deriv f t| ≤ m) →
      ∃ (s : ScanPooled.Setup f D y (H i) τ σ C c (L i) (N i))
        (E : Set (Fin (N i) → ℝ)), MeasurableSet E ∧
        (data f (N i)).real E ≤ J/(L i)^6 ∧
        ∀ {A : Finset (Fin (N i))} {P : Measure (Input A.card)}, Coupled s A P →
        ∀ᵐ ω ∂joint f y (H i) τ A P,
          readout f y (H i) τ A ω ∉ E → ω ∉ miss s A →
          Tests s A ω α (r*d) (R*d) (x i) (err i) := by
  obtain ⟨C,c,hC,hc,hk⟩ := exists_uniformKMT
  obtain ⟨J,hJ,henv⟩ := ScanLongEnvelope.envelope
  let K := coeff τ b B M C c
  let Z := amp b B U R r
  let J₀ := ScanDominate.factor τ b M K
  have hK : 0 ≤ K := hm.trans (le_max_left ..)
  have hZ : 0 ≤ Z := (by norm_num : (0:ℝ) ≤ 6).trans (amp_ge ..)
  have hU : 0 ≤ J₀ := ScanDominate.factor_nonneg ht hb hm hK
  refine ⟨C,c,J,hC,hc,hJ,_,ScanScoreRate.zero reg hβ hx hU α b r Z,?_⟩
  have hrel := (ScanSpeed.relative_zero reg K).eventually (gt_mem_nhds zero_lt_one)
  have hzero : Tendsto (fun i => H i * L i) atTop (𝓝 0) := by
    simpa only [rpow_one] using reg.h_pow zero_lt_one 1
  have hsize := (hzero.mul_const (ScanLongEnvelope.size B U R)).eventually
    (gt_mem_nhds (show (0:ℝ)*_ < 1/2 by rw [zero_mul]; norm_num))
  have hs := ((reg.h_zero).mul_const M).eventually
    (gt_mem_nhds (show (0:ℝ)*M < b by rwa [zero_mul]))
  filter_upwards [ScanScoreRate.ready reg hβ hr hZ b J₀,hrel,hsize,hs,
    ScanCalibrate.eventually_setup reg ht hb hk hC hc,reg.size.eventually (eventually_ge_atTop 2),
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one),reg.cube,reg.level_le]
    with i rd hrel' hsize' hs' hsetup hn hh heq hl f D y σ d m hf hd hdl hmn hder sm hloc
  let s := hsetup hf sm.tile sm.start sm.stop sm.sign sm.lower
  have hy := left_mem_Icc.mpr
    (le_add_of_nonneg_right (a := y) (mul_nonneg rd.pos.le ht.le))
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨sm.start,hy.2.trans sm.stop⟩
  have hfy := ext_eq (f := f) hy'
  obtain ⟨hsz,hamp⟩ := envelope_scale hb hmn hR hd hder B
  have hi : H i * ScanLongEnvelope.size B m (R*d) ≤ 1/2 := by
    have hsz' : 0 ≤ ScanLongEnvelope.size B U R := by unfold ScanLongEnvelope.size; positivity
    refine (mul_le_mul_of_nonneg_left
      (hsz.trans (mul_le_mul_of_nonneg_left hdl hsz')) rd.pos.le).trans ?_
    rw [mul_comm _ (L i),← mul_assoc]
    exact hsize'.le
  obtain ⟨E,hE,hbound,hobs⟩ := henv hf hn hy' rd.pos hh.le rd.level heq hb
    ((sm.lower y hy).trans_eq hfy) (hfy.symm.trans_le (sm.upper y hy)) hmn
    (mul_nonneg hR (zero_le_one.trans hd)) hloc hi
  refine ⟨s,E,hE,hbound,?_⟩
  intro A P k
  filter_upwards [k.realised,k.sample.quasiMeasurePreserving.ae (ae_restrict_of_ae hobs)]
    with ω hw hω hgood hmiss
  have hzk : 2*ScanLongEnvelope.K b B U R ≤ Z*√r :=
    (div_le_iff₀ (sqrt_pos.mpr hr)).mp
      (show 2*ScanLongEnvelope.K b B U R / √r ≤ Z from le_max_right ..)
  refine StationaryEmpirical.at_sample k sm hb hm ha hr hl heq.symm hs'.le
    (K:=K) (Z:=Z) rfl (amp_ge ..) hzk hd hU hrel'.le rd hmiss hw.1 ?_ (x i)
  rw [hfy]
  intro t ht' ht''
  exact (hω hgood σ sm.sign t ht' ht'').trans
    (mul_le_mul_of_nonneg_right hamp (sqrt_nonneg _))

end OracleCount.Penalised.Extreme.Fast.StationaryEmpirical
