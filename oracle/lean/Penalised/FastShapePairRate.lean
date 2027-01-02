module
public import Penalised.FastScanSampleRate
public import Penalised.FastTouch
public import Penalised.FastShapeLocalPair
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Touching pairs at level L plus a fixed multiple of log L.
The same mesh works for a window of length D h and the full interval.
An extra power of L in the catalogue compensates for each requested
power in the remainder estimate. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapePairRate
open Real Filter Topology MeasureTheory Set ScanSampleRate ScanBlocks

def bands (L : ℝ) := ⌈3*L⌉₊
def overhead (j : ℕ) (L : ℝ) := L^(j+17)
def base (j : ℕ) (L : ℝ) := cutoff L (overhead j L) (1/L)
def correction (j : ℕ) (α β L v : ℝ) :=
  shift v (2*β/(mesh L*α)) (Extreme.level L (overhead j L))
def bound (α β : ℝ) := 8*√(2*β/α)+16
def factor (j : ℕ) (α β : ℝ) := 4*((j:ℝ)+18)+3+16*bound α β
def localSize (j : ℕ) (L : ℝ) := 1/L^j
def globalSize (j : ℕ) (h L : ℝ) := (1/h)/L^j

variable {α β v D u L w h : ℝ} {j : ℕ}

theorem shift_bound (ha : 0 < α) (hb : 0 < β)
    (hl : 1 ≤ L) (hv : 4*L^3 ≤ v) (hx : Extreme.level L (overhead j L) ≤ 2*L) :
    correction j α β L v * √L ≤ bound α β := by
  have hp := zero_lt_one.trans_le hl
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hk : L^4 ≤ (mesh L:ℝ) := Nat.le_ceil _
  have hk' : 0 < (mesh L:ℝ) := lt_of_lt_of_le (by positivity) hk
  let ρ := 2*β/(mesh L*α)
  let z := √(L/v)
  let c := √(2*β/α)
  have hz : 0 ≤ z := sqrt_nonneg _
  have hc : 0 ≤ c := sqrt_nonneg _
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hρ' : ρ*L^2 ≤ c^2 := by
    unfold ρ c
    rw [sq_sqrt (by positivity)]
    field_simp
    exact (pow_le_pow_right₀ hl (by decide : 2 ≤ 4)).trans hk
  have hr : √(ρ+1/v)*L ≤ c + L*z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),add_sq,mul_pow]
    have hzz : z^2 = L/v := sq_sqrt (by positivity)
    rw [hzz]
    have h1 : 1/v ≤ L/v := div_le_div_of_nonneg_right hl hv'.le
    linarith only [hρ',mul_le_mul_of_nonneg_right h1 (sq_nonneg L),
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc) (mul_nonneg hp.le hz)]
  have h2 : √(2*Extreme.level L (overhead j L)) ≤ 2*√L := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hp.le]
    exact ⟨by positivity,by linarith⟩
  have h3 : √(ρ+1/v)*√(2*Extreme.level L (overhead j L))*√L ≤ 2*(c+L*z) := by
    calc
      _ ≤ √(ρ+1/v)*(2*√L)*√L := by gcongr
      _ = 2*(√(ρ+1/v)*L) := by
        rw [mul_assoc, mul_assoc,← sq,sq_sqrt hp.le]; ring
      _ ≤ _ := by gcongr
  have h4 : 2*Extreme.level L (overhead j L)/3/√v * √L ≤ 2*L*z := by
    rw [div_mul_eq_mul_div, mul_div_assoc,← sqrt_div hp.le]
    exact mul_le_mul_of_nonneg_right (by linarith) hz
  have h5 : L*z ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,show z^2 = L/v from sq_sqrt (by positivity),
      ← mul_div_assoc,div_le_iff₀ hv']
    linarith only [hv,pow_nonneg hp.le 3]
  unfold correction shift bound
  linarith only [h3,h4,h5]

theorem calibrate (ha : 0 < α) (hb : 0 < β) (hl : 2 ≤ L) (hlog : 1 ≤ log L)
    (hbnd : bound α β ≤ √L) (hv : 4*L^3 ≤ v)
    (hx : Extreme.level L (overhead j L) ≤ 2*L) :
    base j L ^ 2 ≤ 4*L ∧ 1 ≤ v ∧ base j L / √v ≤ 1/L ∧
    correction j α β L v ≤ base j L ∧
    (base j L + 2*correction j α β L v)^2 + 1 ≤ L + factor j α β*log L := by
  have h₁ : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hv1 : 1 ≤ v := by linarith [one_le_pow₀ (n := 3) h₁]
  have hv' := zero_lt_one.trans_le hv1
  have hH : 1 ≤ overhead j L := one_le_pow₀ h₁
  have hc : 0 < 1/L := by positivity
  have hc' : 1/L ≤ 1/2 := by gcongr
  have hsize : 2*Extreme.level L (overhead j L) ≤ (1/L)^2*v := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hv,mul_le_mul_of_nonneg_right hx (sq_nonneg L)]
  obtain ⟨hadm,hbase⟩ := calibration h₁ hH hc hc' hv' hsize
  have hx' : 2*(log (overhead j L)+log L) ≤ L := by unfold Extreme.level at hx; linarith
  rw [mul_right_comm (2:ℝ) _ L, mul_assoc, mul_one_div, div_self hp.ne'] at hbase
  have hbase4 : base j L ^ 2 ≤ 4*L := by unfold base; linarith only [hbase,hx',hl]
  have hbase2 : base j L ≤ 2*√L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp.le]; linarith
  have hbase1 : 1 ≤ base j L := (cutoff_spec h₁ hH hc.le (by linarith)).1
  have hd := shift_bound ha hb h₁ hv hx
  have hx0 : 0 ≤ Extreme.level L (overhead j L) := by
    unfold Extreme.level; linarith [log_nonneg hH]
  have hd0 : 0 ≤ correction j α β L v := by unfold correction shift; positivity
  have hd1 : correction j α β L v ≤ base j L := by
    refine le_trans ?_ hbase1
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hp)
    simpa using hd.trans hbnd
  refine ⟨hbase4,hv1,hadm,hd1,?_⟩
  have hprice : (base j L + 2*correction j α β L v)^2 ≤
      base j L ^ 2 + 16*bound α β := by
    linarith only [hd,mul_le_mul_of_nonneg_right hd1 hd0,
      mul_le_mul_of_nonneg_right hbase2 hd0]
  unfold overhead at hbase
  rw [log_pow] at hbase
  push_cast at hbase
  have hd' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ bound α β by unfold bound; positivity)
  unfold base overhead at hprice ⊢
  unfold factor
  linarith only [hprice,hbase,hd',hlog]

private theorem catalogue (hL : 1 ≤ L) (hh : 0 < h) (hw : w = h*width L)
    (hb : base j L ^ 2 ≤ 4*L) (hD : 0 ≤ D) (hbig : 6144*(D+1) ≤ L) :
    (∀ p q : ℝ, p ≤ q → q-p ≤ D*h →
      4*(bands L:ℝ)^2*(mesh L:ℝ)^3*((q-p)/w+1)*base j L^2 ≤
        localSize j L * exp (L/2) * overhead j L) ∧
    8*(bands L:ℝ)^2*(mesh L:ℝ)^3/w*base j L^2 ≤
      globalSize j h L * exp (L/2) * overhead j L ∧
    12*(mesh L:ℝ)^2/w ≤ globalSize j h L * exp (L/2) * overhead j L := by
  have hp := zero_lt_one.trans_le hL
  have hw' : 0 < w := by rw [hw,width]; positivity
  have hk : (mesh L:ℝ) ≤ 2*L^4 := by
    unfold mesh
    linarith [Nat.ceil_lt_add_one (show 0 ≤ L^4 by positivity),one_le_pow₀ (n:=4) hL]
  have hn : (bands L:ℝ) ≤ 4*L := by
    unfold bands
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 3*L by positivity)]
  have hm : 12*(bands L:ℝ)^2*(mesh L:ℝ)^3*base j L^2 ≤ 6144*L^15 := by
    calc
      _ ≤ 12*(4*L)^2*(2*L^4)^3*(4*L) := by gcongr
      _ = _ := by ring
  have hmass : h/w ≤ exp (L/2)*L := by
    rw [hw,width,show h/(h*exp (-L/2-log L/3)) = 1/exp (-L/2-log L/3) by field_simp]
    rw [one_div,← exp_neg,neg_sub,neg_div,sub_neg_eq_add,exp_add,mul_comm]
    gcongr
    exact (exp_le_exp.mpr (by linarith [log_nonneg hL] : log L/3 ≤ log L)).trans_eq (exp_log hp)
  have hle : w ≤ h := by
    rw [hw]
    exact mul_le_of_le_one_right hh.le (exp_le_one_iff.mpr (by linarith [log_nonneg hL]))
  have hbase : 6144*L^15*((D+1)*(h/w)) ≤ localSize j L * exp (L/2) * overhead j L := by
    calc
      _ = 6144*(D+1)*L^15*(h/w) := by ring
      _ ≤ L*L^15*(exp (L/2)*L) := by gcongr
      _ = _ := by unfold localSize overhead; rw [pow_add]; field_simp
  have hglob : 6144*L^15/w ≤ globalSize j h L * exp (L/2) * overhead j L := by
    have hz := le_mul_of_one_le_left (div_nonneg hh.le hw'.le)
      (le_add_of_nonneg_left hD : 1 ≤ D+1)
    apply le_of_mul_le_mul_right _ hh
    calc
      _ = 6144*L^15*(h/w) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hz (by positivity)).trans (hbase.trans_eq (by
        unfold localSize globalSize;field_simp))
  refine ⟨?_,?_,?_⟩
  · intro p q hpq hq
    have hs : (q-p)/w+1 ≤ (D+1)*(h/w) := by
      rw [← mul_div_assoc,add_comm (_/w),add_div_eq_mul_add_div _ _ hw'.ne']
      gcongr
      linarith
    rw [mul_right_comm _ _ (base j L^2)]
    refine le_trans ?_ hbase
    have := sub_nonneg.mpr hpq
    refine mul_le_mul ?_ hs (by positivity) (by positivity)
    exact le_trans (by gcongr; norm_num) hm
  · rw [div_mul_eq_mul_div]
    refine le_trans ?_ hglob
    exact div_le_div_of_nonneg_right (le_trans (by gcongr; norm_num) hm) hw'.le
  refine le_trans (div_le_div_of_nonneg_right ?_ hw'.le) hglob
  calc
    _ ≤ 12*(2*L^4)^2 := by gcongr
    _ = 48*L^8 := by ring
    _ ≤ 6144*L^15 := mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hL (by decide : 8 ≤ 15)) (by positivity) (by norm_num)

private theorem cover (hL : 2 ≤ L) (hl : 8*log L ≤ L) (hh : 0 < h) (hw : w = h*width L) :
    h*L^3 < 2^bands L*w := by
  have hp : 0 < L := by linarith
  have hw' : 0 < w := by rw [hw,width]; positivity
  have hb : 3*L ≤ (bands L:ℝ) := Nat.le_ceil _
  have hc : 3*L*(1/2) ≤ (bands L:ℝ)*log 2 :=
    mul_le_mul hb (by linarith [Real.log_two_gt_d9]) (by norm_num) (by positivity)
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul hh.ne' (by positivity),log_pow,log_mul (by positivity) hw'.ne',log_pow,
    hw,log_mul hh.ne' (by unfold width;positivity),width,log_exp]
  push_cast
  linarith

structure Ready (j : ℕ) (α β D : ℝ) (n : ℕ) (L h w : ℝ) : Prop where
  n_large : 2 ≤ n
  large : 2 ≤ L
  scale : 0 < h
  positive : 0 < w
  unit : w ≤ 1
  window : h*L^3 ≤ 1
  short : 3*β*(h*L^3) ≤ 1/2
  grid : 4 ≤ mesh L
  bands_ok : h*L^3 < 2^bands L*w
  overhead_ok : 1 ≤ overhead j L
  mass_ok : 1 ≤ n*α*w/2
  admissible : base j L / √(n*α*w/2) ≤ 1/L
  rounding : correction j α β L (n*α*w/2) ≤ base j L
  level_ok : (base j L + 2*correction j α β L (n*α*w/2))^2 + 1 ≤ L+factor j α β*log L
  local_card : ∀ p q : ℝ, p ≤ q → q-p ≤ D*h →
      4*(bands L:ℝ)^2*(mesh L:ℝ)^3*((q-p)/w+1)*base j L^2 ≤
        localSize j L * exp (L/2) * overhead j L
  global_card : 8*(bands L:ℝ)^2*(mesh L:ℝ)^3/w*base j L^2 ≤
      globalSize j h L * exp (L/2) * overhead j L
  single_card : 12*(mesh L:ℝ)^2/w ≤ globalSize j h L * exp (L/2) * overhead j L

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {L h w : ι → ℝ}

theorem ready (r : Regime l n L h w) (ha : 0 < α) (hb : 0 < β) (hD : 0 ≤ D) (j : ℕ) :
    ∀ᶠ i in l, Ready j α β D (n i) (L i) (h i) (w i) := by
  have hlog : Tendsto (fun i => log (L i)/L i) l (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp r.level)
  have hu : Tendsto (fun i => h i*(L i)^3) l (𝓝 0) := by
    simpa only [rpow_one,rpow_natCast] using r.h_pow zero_lt_one ((3:ℕ):ℝ)
  have h' := hu.const_mul (3*β)
  rw [mul_zero] at h'
  filter_upwards [r.size.eventually (eventually_ge_atTop 2),
    r.level.eventually (eventually_ge_atTop 2),
    r.level.eventually (eventually_ge_atTop (6144*(D+1))),
    (tendsto_sqrt_atTop.comp r.level).eventually (eventually_ge_atTop (bound α β)),
    (tendsto_log_atTop.comp r.level).eventually (eventually_ge_atTop 1),
    hlog.eventually (gt_mem_nhds (show 0 < 1/(2*(j:ℝ)+40) by positivity)),
    r.level_error.eventually (gt_mem_nhds (show 0 < √(α/8) by positivity)),
    r.pos,r.width_eq,r.pos_w,r.pos_n,hu.eventually (gt_mem_nhds zero_lt_one),
    h'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    r.h_zero.eventually (gt_mem_nhds zero_lt_one)] with i hn hl hb' hbound hlog' he hm
      hh hw hw' hn' hu' hs hh'
  change 1 ≤ log (L i) at hlog'
  have hp : 0 < L i := by linarith
  have hl1 : 1 ≤ L i := by linarith
  have hlg : (2*(j:ℝ)+40)*log (L i) ≤ L i := by
    rw [div_lt_div_iff₀ hp (by positivity)] at he
    linarith
  have hv : 4*(L i)^3 ≤ n i*α*w i/2 := by
    have hi := pow_le_pow_left₀ (by positivity) hm.le 2
    rw [mul_pow,div_pow,sq_sqrt hp.le,sq_sqrt (by positivity),sq_sqrt (by positivity),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hi
    linarith
  have hx : Extreme.level (L i) (overhead j (L i)) ≤ 2*L i := by
    rw [Extreme.level,overhead,log_pow]
    push_cast
    linarith
  have h8 : 8*log (L i) ≤ L i := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (log_nonneg hl1)]
  have hk : 4 ≤ mesh (L i) := by
    have hm : (4:ℝ) ≤ mesh (L i) := le_trans (by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 4]) (Nat.le_ceil ((L i)^4))
    exact_mod_cast hm
  have hw1 : w i ≤ 1 := by
    rw [hw,width]
    exact (mul_le_of_le_one_right hh.le (exp_le_one_iff.mpr (by linarith))).trans hh'.le
  obtain ⟨hb2,hv1,hadm,hd,hprice⟩ := calibrate ha hb hl hlog' hbound hv hx
  obtain ⟨hc,hg,hsg⟩ := catalogue hl1 hh hw hb2 hD hb'
  exact ⟨hn,hl,hh,hw',hw1,hu'.le,hs.le,hk,cover hl h8 hh hw,
    one_le_pow₀ hl1,hv1,hadm,hd,hprice,hc,hg,hsg⟩

variable {f g : ℝ → ℝ}

/-- Uniform over deterministic windows of length at most D h. Taking
j = 5 gives a probability bound of order L⁻⁶. The shared knot of a
touching pair lies in the window, while its two bins may leave it. -/
theorem windows (r : Regime l n L h w) (ha : 0 < α) (hb : 0 < β)
    (hD : 0 ≤ D) (j : ℕ) (hd : Dens f g) (hf : Slopes f α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ D*h i →
      ∃ E : Set (Fin (n i) → ℝ), MeasurableSet E ∧
        (law (densLaw f) (n i)).real E ≤ C/(L i)^(j+1) ∧
        ∀ X ∉ E, ShapeLocalPair.Good (densLaw f) X (w i) (h i*(L i)^3) p q
          (L i+factor j α β*log (L i)) := by
  obtain ⟨B,hB,hall⟩ := ShapeLocalPair.local_bound
  have hB' := zero_lt_one.trans_le hB
  let C := 32*exp 4+2*B*(4*β/α+1)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [ready r ha hb hD j] with i H p q hp hpq hq hl
  have hL : 1 < L i := by linarith only [H.large]
  have hL' := zero_lt_one.trans hL
  have hd' : 0 < localSize j (L i) := by unfold localSize; positivity
  obtain ⟨E,he,hm,hg⟩ := hall hd H.n_large hf ha hb H.positive H.unit H.grid H.bands_ok
    H.short H.large H.overhead_ok hd' (one_div_pos.mpr hL').le ((div_lt_one hL').mpr hL)
    hp hpq hq (H.local_card p q hpq hl) H.mass_ok H.admissible H.rounding
  refine ⟨E,he,hm.trans_eq (by unfold localSize C; rw [pow_succ]; ring),fun X hX => ?_⟩
  exact ⟨fun e hs hk => ((hg X hX).1 e hs hk).trans H.level_ok,
    fun a b hp' hq' hw' hu => ((hg X hX).2 a b hp' hq' hw' hu).trans H.level_ok⟩

/-- Sum of positive excesses for any simultaneous disjoint packing
of singles and pairs. Disjointness is only required within each class. -/
def Packing {n : ℕ} (Q : Measure ℝ) (w u T : ℝ) (X : Fin n → ℝ) (R : ℝ) :=
  ∀ (S : Finset Cuts) (I : Bins), (∀ e ∈ S, short w u e) → separated S →
    (∀ e ∈ I, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ w ≤ e.2-e.1 ∧ e.2-e.1 ≤ u) →
    (↑I : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2) →
    (∑ e ∈ S, pairExcess Q T e X) +
    (∑ e ∈ I, max (score Q (Ico e.1 e.2) X ^ 2 - T) 0) ≤ R

theorem global_bound (r : Regime l n L h w) (ha : 0 < α) (hb : 0 < β)
    (j : ℕ) (hd : Dens f g) (hf : Slopes f α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∃ R : (Fin (n i) → ℝ) → ℝ,
      (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) (n i)) ∧
      (∫ X, R X ∂law (densLaw f) (n i)) ≤ C/(h i * (L i)^(j+1)) ∧
      ∀ᵐ X ∂law (densLaw f) (n i), Packing (densLaw f) (w i) (h i*(L i)^3)
        (L i+factor j α β*log (L i)) X (R X) := by
  obtain ⟨A,hA,hsingle⟩ := calibrated_short
  obtain ⟨B,hB,hpair⟩ := touching_pairs
  have hB' := zero_lt_one.trans_le hB
  have hA' := zero_lt_one.trans_le hA
  let C := 32*exp 4+2*B*(4*β/α+1) + (8+A*(4*β/α+1))
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [ready r ha hb (le_refl 0) j] with i H
  have hL : 1 < L i := by linarith only [H.large]
  have hL' := zero_lt_one.trans hL
  have hh := H.scale
  have hsize : 0 < globalSize j (h i) (L i) := by unfold globalSize; positivity
  have htilt := (one_div_pos.mpr hL').le
  have htilt' := (div_lt_one hL').mpr hL
  obtain ⟨R,hR,iR,eR,_,pR⟩ := hpair hd H.n_large hf ha hb H.positive H.unit H.grid
    H.bands_ok H.short H.large H.overhead_ok hsize htilt htilt' H.global_card H.mass_ok
    H.admissible H.rounding
  obtain ⟨P,hP,iP,eP,_,pP⟩ := hsingle hd H.n_large hf ha hb H.positive H.window H.grid
    H.short hL.le H.overhead_ok hsize htilt htilt' H.single_card H.mass_ok H.admissible H.rounding
  refine ⟨fun X => R X + P X,fun X => add_nonneg (hR X) (hP X),iR.add iP,?_,?_⟩
  · rw [integral_add iR iP]
    exact (add_le_add eR eP).trans_eq (by unfold C globalSize; rw [pow_succ]; ring)
  let v := (n i:ℝ)*α*w i/2
  have hv : 1 ≤ v := H.mass_ok
  have hx : 0 ≤ Extreme.level (L i) (overhead j (L i)) := by
    unfold Extreme.level; linarith [log_nonneg hL.le,log_nonneg H.overhead_ok]
  have hδ : 0 ≤ correction j α β (L i) v := by
    have := zero_lt_one.trans_le hv
    unfold correction shift
    positivity
  have ht : (base j (L i) + 2*correction j α β (L i) v)^2 ≤ L i + factor j α β*log (L i) :=
    (le_add_of_nonneg_right zero_le_one).trans H.level_ok
  have ht' : (base j (L i) + correction j α β (L i) v)^2 ≤ L i + factor j α β*log (L i) := by
    have hbp : 0 ≤ base j (L i) := sqrt_nonneg _
    exact (pow_le_pow_left₀ (add_nonneg hbp hδ) (by linarith) 2).trans ht
  filter_upwards [pR,pP] with X hX hX' S I hs hs' hi hi'
  refine add_le_add (le_trans ?_ (hX S hs hs')) (le_trans ?_ (hX' I hi hi'))
  · exact Finset.sum_le_sum fun e _ => max_le_max (sub_le_sub_left ht _) le_rfl
  exact Finset.sum_le_sum fun e _ => max_le_max (sub_le_sub_left ht' _) le_rfl

/-- Global form with an arbitrary real power A in the expectation
bound. There is no coupling-success event in this statement. -/
theorem global_power (r : Regime l n L h w) (ha : 0 < α) (hb : 0 < β)
    (A : ℝ) (hd : Dens f g) (hf : Slopes f α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∃ R : (Fin (n i) → ℝ) → ℝ,
      (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) (n i)) ∧
      (∫ X, R X ∂law (densLaw f) (n i)) ≤ C/(h i * (L i)^A) ∧
      ∀ᵐ X ∂law (densLaw f) (n i), Packing (densLaw f) (w i) (h i*(L i)^3)
        (L i+factor ⌈A⌉₊ α β*log (L i)) X (R X) := by
  obtain ⟨C,hC,h⟩ := global_bound r ha hb ⌈A⌉₊ hd hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,r.pos,r.level.eventually (eventually_ge_atTop 1)] with i hi hh hl
  obtain ⟨R,hR,iR,eR,pR⟩ := hi
  refine ⟨R,hR,iR,eR.trans ?_,pR⟩
  have := zero_lt_one.trans_le hl
  refine div_le_div_of_nonneg_left hC.le (by positivity)
    (mul_le_mul_of_nonneg_left ?_ hh.le)
  rw [← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le hl ?_
  push_cast
  linarith [Nat.le_ceil A]

end OracleCount.Penalised.Extreme.Fast.ShapePairRate
