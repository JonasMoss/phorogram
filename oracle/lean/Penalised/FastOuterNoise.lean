module
public import Penalised.FastOuterTrend
public import Penalised.FastScanCalibrate
public import Penalised.FastScanCellScale
import Mathlib.Tactic

/-! Source bounds for the lower exterior comparison. The ordinary coupling
event supplies an absolute bound on the exchanged long path. A single
extra event on this path controls its oscillation on all possible cores,
including those meeting a mesh boundary. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterNoise
open MeasureTheory Set Real ScanCellScale ScanMeshSwap
open OracleCount.Penalised.Local

variable {W : Path} {h τ L t u T o M ξ J H K : ℝ} {n : ℕ}

/-- All intervals up to the core duration, with no lower length limit. -/
def bad (τ L : ℝ) : Set Path :=
  {W | ∃ t ∈ Icc 0 τ, ∃ u ∈ Icc 0 τ, t ≤ u ∧ u-t ≤ duration L ∧
    16*√(duration L*log L) < |W u-W t|}

theorem bad_meas (τ L : ℝ) : MeasurableSet (bad τ L) := by
  apply IsOpen.measurableSet
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro W ⟨t,ht,u,hu,htu,hd,h⟩
  exact ⟨{Y : Path | 16*√(duration L*log L) < |Y u-Y t|},
    fun _ hy => ⟨t,ht,u,hu,htu,hd,hy⟩,isOpen_lt continuous_const (by fun_prop),h⟩

private theorem adjacent (hh : 0 < h) (ht : t ∈ Icc 0 (n*h)) (hn : 0 < n)
    (htu : t ≤ u) (hd : u-t ≤ h)
    (ho : ∀ i < n+1, oscillation (ScanMeshSwap.cell hh i) M W) :
    |W u-W t| ≤ 2*M := by
  obtain ⟨i,hi,hit⟩ := locate hh hn ht
  let c := ScanMeshSwap.cell hh i
  have hu : |W c.right-W t| ≤ M :=
    ho i (by omega) _ (right_mem_Icc.mpr c.lt.le) t hit
  rcases le_total u c.right with h|h
  · have hu' := ho i (by omega) u ⟨hit.1.trans htu,h⟩ t hit
    linarith only [hu',(abs_nonneg _).trans hu]
  have h' : u ≤ (ScanMeshSwap.cell hh (i+1)).right := by
    have h₁ := hit.2
    simp only [ScanMeshSwap.cell,Nat.cast_add,Nat.cast_one] at h₁ ⊢
    linarith only [h₁,hd]
  have hw := ho (i+1) (by omega) u ⟨h,h'⟩ c.right
    (left_mem_Icc.mpr (ScanMeshSwap.cell hh (i+1)).lt.le)
  exact (abs_sub_le _ (W c.right) _).trans ((add_le_add hw hu).trans_eq (two_mul M).symm)

/-- A mesh of spacing duration L needs one extra cell beyond the tile.
Every core is contained in the union of two consecutive mesh cells. -/
theorem bad_le (hτ : 0 < τ) (hL : 1 ≤ L) :
    wiener.real (bad τ L) ≤ 8*(τ+2)/L^7 := by
  have hp := zero_lt_one.trans_le hL
  have hd := duration_pos hp
  let N := ScanMeshSwap.count τ (duration L)
  let C := controlled hd (N+1) (8*√(duration L*log L))
  have sub : (Prod.fst : Path × Path → Path) ⁻¹' bad τ L ⊆ Cᶜ := by
    rintro q ⟨t,ht,u,_,htu,hsize,hbad⟩ hg
    have h := adjacent hd (show t ∈ Icc 0 (N*duration L) from
      ⟨ht.1,ht.2.trans (covers hd τ)⟩) (count_pos hd hτ) htu hsize
      (W := q.1) (M := 8*√(duration L*log L)) (fun i hi => (hg i hi).1)
    linarith only [h,hbad]
  have he : ScanExchange.law.real (Prod.fst ⁻¹' bad τ L) = wiener.real (bad τ L) :=
    measurePreserving_fst.measureReal_preimage (bad_meas τ L).nullMeasurableSet
  have hscale : 1 ≤ L*duration L := by
    rw [scale_eq hp]
    exact one_le_rpow hL (by norm_num)
  have hn : ((N+1:ℕ):ℝ) ≤ (τ+2)*L := by
    have h : τ/duration L ≤ τ*L := by
      rw [div_le_iff₀ hd,mul_assoc]
      exact le_mul_of_one_le_right hτ.le hscale
    have h' : (N:ℝ) < τ/duration L+1 := count_lt hd hτ
    push_cast
    linarith only [h,h',hL]
  have ht := log_tail hd (N+1) hL (by norm_num : (0:ℝ) ≤ 8)
  rw [show -((8:ℝ)^2)/8 = -(↑(8:ℕ) : ℝ) by norm_num,
    Real.rpow_neg hp.le,Real.rpow_natCast] at ht
  rw [← he]
  refine (measureReal_mono sub).trans (ht.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 8)) (by positivity)).trans_eq ?_))
  field_simp

theorem core (hg : W ∉ bad τ L) (hH : 16 ≤ H) (ho : 0 ≤ o)
    (hT : T ≤ duration L) (hend : o+T ≤ τ) (ht : t ∈ Icc o (o+T)) :
    ∀ s ∈ Icc o (o+T), |W s-W t| ≤ H*√(duration L*log L) := by
  intro s hs
  have ht' : t ∈ Icc 0 τ := ⟨ho.trans ht.1,ht.2.trans hend⟩
  have hs' : s ∈ Icc 0 τ := ⟨ho.trans hs.1,hs.2.trans hend⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hH (sqrt_nonneg _))
  rcases le_total t s with h|h
  · exact le_of_not_gt fun he => hg ⟨t,ht',s,hs',h,by linarith only [hT,hs.2,ht.1],he⟩
  rw [abs_sub_comm]
  exact le_of_not_gt fun he => hg ⟨s,hs',t,ht',h,by linarith only [hT,ht.2,hs.1],he⟩

open ScanTransfer ScanHungarian ScanPooled ScanPhysical

variable {I : Finset (Fin n)} {P : Measure (Input I.card)} {f g D : ℝ → ℝ}
  {y σ C c b U p q w d R α z β S B C₀ Q : ℝ}
  {s : ScanPooled.Setup f D y h τ σ C c L n} {ω : Space I}

/-- The extra failure is charged once on the exchanged motion, with
the full exterior mass of the label slice. -/
def extra (s : ScanPooled.Setup f D y h τ σ C c L n) (I : Finset (Fin n)) : Set (Space I) :=
  {ω | (pair s.mesh τ ω.2).1 ∈ bad τ L}

theorem extra_meas (s : ScanPooled.Setup f D y h τ σ C c L n) (I : Finset (Fin n)) :
    MeasurableSet (extra s I) := by
  have hp : Measurable (paths (n := I.card)) := measurable_fst.fst.prodMk measurable_snd
  have hp' : Measurable (pair (m := I.card) s.mesh τ) :=
    (swap_law _ _).measurable.comp hp
  exact (hp'.fst.comp measurable_snd) (bad_meas ..)

theorem extra_le (k : Coupled s I P) :
    (joint f y h τ I P).real (extra s I) ≤
      8*(τ+2)/L^7 * (joint f y h τ I P).real univ := by
  have := s.dens.prob
  have := k.expmt.prob
  have he : MeasurePreserving (fun u : Input I.card => (pair s.mesh τ u).1) P wiener :=
    measurePreserving_fst.comp (pair_law k.expmt s.mesh)
  exact ScanAggregate.prod_error
    ((he.measureReal_preimage (bad_meas τ L).nullMeasurableSet).le.trans
      (bad_le s.tile.length s.ready.large.le))

theorem combined_le (k : Coupled s I P) :
    (joint f y h τ I P).real (miss s I ∪ extra s I) ≤
      (C+18*τ+28)/L^6 * (joint f y h τ I P).real univ := by
  have := s.dens.prob
  have := k.expmt.prob
  refine (measureReal_union_le ..).trans ((add_le_add k.miss_le (extra_le k)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have ht := s.tile.length
  have hl := s.ready.large
  have h₀ := zero_lt_one.trans hl
  calc
    _ ≤ (C+10*τ+12)/L^6 + 8*(τ+2)/L^6 := by
      gcongr
      · exact hl.le
      · norm_num
    _ = _ := by rw [← add_div]; ring

/-- The constant for the tile count only uses the density bounds on
the tile. There is no logarithmic comparison between L and n here. -/
def countCoeff (τ b U : ℝ) := 8*√(τ*U)/√b

theorem fluct (k : Coupled s I P) (hb : 0 < b) (hv : b ≤ ext f y)
    (hu : ScanDensityClock.mass (ext f) y h τ ≤ U*(h*τ)) :
    |ScanTransfer.fluct I.card σ (n*h*ext f y) (n*ScanDensityClock.mass (ext f) y h τ)| ≤
      countCoeff τ b U * √(log L) := by
  have hn' := k.count.pos s.ready.large s.size
  have hn : 0 < (n:ℝ) := by exact_mod_cast hn'.trans_le (show I.card ≤ n by simpa using I.card_le_univ)
  have hU := pos_of_mul_pos_left (s.tile.mass_pos.trans_le hu)
    (mul_nonneg s.tile.scale.le s.tile.length.le)
  refine ScanCalibrate.fluct_bound k.count (log_pos s.ready.large).le s.sign
    (mul_pos hn s.tile.scale) hb s.tile.length hU ?_ hv le_rfl
  exact (mul_le_mul_of_nonneg_left hu hn.le).trans_eq (by ring)

theorem mass_le (s : ScanPooled.Setup f D y h τ σ C c L n) (hs : Slopes (ext f) b U) :
    ScanDensityClock.mass (ext f) y h τ ≤ U*(h*τ) := by
  rw [s.tile.mass_eq]
  simpa only [add_sub_cancel_left] using
    (hs _ _ s.start (le_add_of_nonneg_right (mul_nonneg s.tile.scale.le s.tile.length.le)) s.stop).2

theorem fluct_of_slopes (k : Coupled s I P) (hb : 0 < b) (hv : b ≤ ext f y)
    (hs : Slopes (ext f) b U) :
    |ScanTransfer.fluct I.card σ (n*h*ext f y) (n*ScanDensityClock.mass (ext f) y h τ)| ≤
      countCoeff τ b U * √(log L) :=
  fluct k hb hv (mass_le s hs)

/-- A common height for the anchors, linear correction, slope and
oscillation. Larger H and K can absorb the remaining geometric bounds. -/
def height (τ b U C₀ R M β : ℝ) :=
  max 16 (max (OuterTrend.coeff b U C₀ R M β)
    (max (2*OuterTrend.motionCoeff τ + countCoeff τ b U)
         ((countCoeff τ b U + OuterTrend.motionCoeff τ)/τ)))

theorem height_pos (τ b U C₀ R M β : ℝ) : 0 < height τ b U C₀ R M β :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) (le_max_left ..)

structure Motion (W : Path) (τ ξ L H K : ℝ) : Prop where
  slope : |(ξ-W τ)/τ| ≤ K/2 * √(log L)
  bridge : ∀ t ∈ Icc 0 τ, |W t+(ξ-W τ)/τ*t| ≤ H*√(log L)
  osc : ∀ {o T t}, 0 ≤ o → T ≤ duration L → o+T ≤ τ → t ∈ Icc o (o+T) →
    ∀ u ∈ Icc o (o+T), |W u-W t| ≤ H*√(duration L*log L)

structure Source (X : Fin n → ℝ) (W : Path) (y h τ v σ a ξ L d R H K : ℝ)
    : Prop extends Motion W τ ξ L H K where
  anchor : ∀ x, d ≤ |x| → |x| ≤ R →
    |ScanObserved.deviation (ScanPower.observed X v σ y h) a L x| ≤ H*√(log L)

theorem Motion.trimmed (hw : Motion W τ ξ L H K) {δ : ℝ}
    (ho : 0 ≤ o) (hT : T ≤ duration L) (hend : o+T+1/L^6 ≤ τ)
    (hδ : 0 < δ) (ht : t ∈ Icc (o+2*δ) (o+T-2*δ)) :
    ∀ u ∈ Icc o (o+T), |W u-W t| ≤ H*√(duration L*log L) :=
  hw.osc ho hT ((le_add_of_nonneg_right (by positivity : 0 ≤ 1/L^6)).trans hend)
    ⟨by linarith only [ht.1,hδ],by linarith only [ht.2,hδ]⟩

/-- The terminal correction and the small-interval estimates both refer
to the exchanged first motion, before translating any cell. -/
theorem motion (hτ : 0 < τ)
    (hx : |ξ| ≤ countCoeff τ b U * √(log L))
    (hw : ∀ t ∈ Icc 0 τ, |W t| ≤ OuterTrend.motionCoeff τ * √(log L))
    (he : W ∉ bad τ L) (hH : height τ b U C₀ R M β ≤ H) (hK : 4*(H+1) ≤ K) :
    Motion W τ ξ L H K := by
  simp only [height,max_le_iff] at hH
  obtain ⟨h₀,_,hb,hs⟩ := hH
  refine ⟨?_,fun t ht => (OuterTrend.bridge hτ hw hx _ ht).trans
    (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)),
    fun ho ht hend h => core he h₀ ho ht hend h⟩
  rw [abs_div,abs_of_pos hτ]
  have hc := (abs_sub ..).trans (add_le_add hx (hw _ (right_mem_Icc.mpr hτ.le)))
  rw [← add_mul] at hc
  refine (div_le_div_of_nonneg_right hc hτ.le).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hs,h₀,hK]) (sqrt_nonneg _)

theorem coupled (k : Coupled s I P) (hb : 0 < b) (hv : b ≤ ext f y)
    (hu : ScanDensityClock.mass (ext f) y h τ ≤ U*(h*τ))
    (hω : ω ∉ miss s I) (he : ω ∉ extra s I)
    (hH : height τ b U C₀ R M β ≤ H) (hK : 4*(H+1) ≤ K) :
    let ξ := ScanTransfer.fluct I.card σ (n*h*ext f y) (n*ScanDensityClock.mass (ext f) y h τ)
    Motion (pair s.mesh τ ω.2).1 τ ξ L H K :=
  motion s.tile.length (fluct k hb hv hu)
    (OuterTrend.motion s.tile.length s.ready.large.le
      (div_le_self zero_le_one (one_le_pow₀ s.ready.large.le)) (on_success hω)) he hH hK

/-- Attach the empirical anchor bound to a motion estimate. The
density in the geometry may be any chosen continuous extension. -/
theorem Motion.attach {X : Fin n → ℝ}
    (hw : Motion W τ ξ L H K) (ready : ShapeLinear.Ready n L h β)
    (shape : ShapeIsolate.Setup f g X α z b U w h L p q Q B C₀)
    (sm : ShapeSpacing.Smooth f D p q y b S M β)
    (hor : σ*D y = |D y|) (hσ : |σ| = 1) (hM : 0 ≤ M) (hβ : 0 < β)
    (hl : p ≤ y-R*h) (hr : y+R*h ≤ q) (hd : h/L^6 ≤ d*h)
    (hH : height τ b U C₀ R M β ≤ H) :
    Source X W y h τ (f y) σ (|D y|/√(f y)) ξ L d R H K := by
  refine ⟨hw,?_⟩
  have hd' : 1/L^6 ≤ d := by
    apply le_of_mul_le_mul_right _ ready.pos
    rwa [mul_comm (1/L^6),mul_one_div]
  intro x hx hx'
  refine (OuterTrend.exterior ready shape.dens shape.slope shape.pos hM hβ
    shape.left shape.right sm shape.good hor hσ hl hr (hd'.trans hx) hx').trans ?_
  simp only [height,max_le_iff] at hH
  exact mul_le_mul_of_nonneg_right hH.2.1 (sqrt_nonneg _)

/-- The four noise hypotheses of the candidate comparison for the
physical sample and the coupled long path, simultaneously on all cores. -/
theorem source (k : Coupled s I P) (ready : ShapeLinear.Ready n L h β)
    (shape : ShapeIsolate.Setup (ext f) g (readout f y h τ I ω) α z b U w h L p q Q B C₀)
    (sm : ShapeSpacing.Smooth (ext f) D p q y b S M β)
    (hor : σ*D y = |D y|) (hM : 0 ≤ M) (hβ : 0 < β)
    (hl : p ≤ y-R*h) (hr : y+R*h ≤ q) (hd : h/L^6 ≤ d*h)
    (hω : ω ∉ miss s I) (he : ω ∉ extra s I)
    (hH : height τ b U C₀ R M β ≤ H) (hK : 4*(H+1) ≤ K) :
    let v := ext f y
    let ξ := ScanTransfer.fluct I.card σ (n*h*v) (n*ScanDensityClock.mass (ext f) y h τ)
    Source (readout f y h τ I ω) (pair s.mesh τ ω.2).1 y h τ v σ (|D y|/√v) ξ L d R H K :=
  (coupled k shape.pos sm.pos (mass_le s shape.slope) hω he hH hK).attach
    ready shape sm hor s.sign hM hβ hl hr hd hH

end OracleCount.Penalised.Extreme.Fast.OuterNoise
