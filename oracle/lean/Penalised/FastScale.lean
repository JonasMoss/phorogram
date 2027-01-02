module
public import Penalised.FastGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Calibration of the fast-width noise estimates. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real Filter Topology

def gap (w : ℕ → ℝ) (n : ℕ) := 2*log ((n:ℝ)^(-(1/3:ℝ))/w n)
def countScale (L : ℕ → ℝ) (n : ℕ) := ((n:ℝ)/L n)^(1/3:ℝ)
def mass (a : ℝ) (w : ℕ → ℝ) (n : ℕ) := n*a*w n/2
def splitAt (d L : ℝ) := 1/(d*L^6)
def mesh (L : ℝ) := ⌈L^4⌉₊
def tiltSize (L v : ℝ) := 2*√(L/v)
def base (L v : ℝ) := cutoff L (L^16) (tiltSize L v)
def slack (a A L v : ℝ) := shift v (2*A/(mesh L*a)) (level L (L^16))
def threshold (a A L v : ℝ) := (base L v + 2*slack a A L v)^2

variable {w L d v : ℕ → ℝ} {a A : ℝ}

structure Dense (w : ℕ → ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < w n
  gap_top : Tendsto (gap w) atTop atTop
  dense : Tendsto (fun n : ℕ => n*w n/log n) atTop atTop

structure Scales (w L d : ℕ → ℝ) : Prop where
  gap_top : Tendsto L atTop atTop
  count_top : Tendsto d atTop atTop
  mass_top : Tendsto (fun n : ℕ => n*w n/L n) atTop atTop
  identity : ∀ᶠ n in atTop, 0 < w n ∧ w n ≤ 1 ∧
    d n * exp (L n/2) * w n * (L n)^(1/3:ℝ) = 1

theorem Dense.scales (h : Dense w) : Scales w (gap w) (countScale (gap w)) := by
  have haux : ∀ᶠ n in atTop, 0 < w n ∧ w n ≤ 1 ∧ gap w n ≤ 2*log n ∧
      countScale (gap w) n * exp (gap w n/2) * w n * (gap w n)^(1/3:ℝ) = 1 := by
    filter_upwards [h.positive,h.gap_top.eventually (eventually_ge_atTop 2),
      h.dense.eventually (eventually_ge_atTop 1),
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop 1),eventually_ge_atTop 2] with n hw hL hd hl hn
    change 1 ≤ log (n:ℝ) at hl
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn0 : 0 < (n:ℝ) := by linarith
    have hl0 : 0 < log (n:ℝ) := by linarith
    have hL0 : 0 < gap w n := by linarith
    have hmass := (le_div_iff₀ hl0).mp hd
    have hu := rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num : -(1/3:ℝ) ≤ 0)
    have hr : 0 < (n:ℝ)^(-(1/3:ℝ))/w n := by positivity
    have he : exp (gap w n/2) = (n:ℝ)^(-(1/3:ℝ))/w n := by
      unfold gap
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log hr]
    refine ⟨hw,?_,?_,?_⟩
    · have hh : 1 ≤ exp (gap w n/2) := one_le_exp_iff.mpr (by linarith)
      rw [he,le_div_iff₀ hw] at hh
      linarith
    · exact mul_le_mul_of_nonneg_left (log_le_log hr ((div_le_iff₀ hw).mpr
        (by linarith))) (by norm_num)
    rw [he,countScale,div_rpow hn0.le hL0.le,rpow_neg hn0.le]
    field_simp
  have hm : Tendsto (fun n => n*w n/gap w n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (h.dense.atTop_div_const (by norm_num : (0:ℝ)<2))
    filter_upwards [haux,h.gap_top.eventually (eventually_ge_atTop 2)] with n hn hl
    rw [show n*w n/log n/2 = n*w n/(2*log n) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hn.1.le)
      (by linarith) (by linarith [hn.2.2.1])
  have hd : Tendsto (fun n : ℕ => (n:ℝ)/gap w n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hm
    filter_upwards [haux,h.gap_top.eventually (eventually_ge_atTop 2)] with n hn hl
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hn.2.1)
      (by linarith)
  exact ⟨h.gap_top,(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hd,hm,
    haux.mono fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.2⟩⟩

theorem Scales.mass_ratio (h : Scales w L d) (ha : 0 < a) :
    Tendsto (fun n => mass a w n/L n) atTop atTop := by
  refine (h.mass_top.const_mul_atTop (show 0 < a/2 by positivity)).congr ?_
  intro n; unfold mass; ring

theorem log_ratio (h : Tendsto L atTop atTop) :
    Tendsto (fun n => log (L n)/L n) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  simpa [Function.comp_def] using hh.comp h

theorem level_ratio (h : Tendsto L atTop atTop) :
    Tendsto (fun n => level (L n) (L n^16)/L n) atTop (𝓝 1) := by
  have hh := (log_ratio h).const_mul 34
  have he : Tendsto (fun n => 1 + 34*(log (L n)/L n)) atTop (𝓝 1) := by
    simpa using hh.const_add 1
  refine he.congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  unfold level
  rw [log_pow]
  push_cast
  field_simp
  ring

theorem tilt_zero (hv : Tendsto (fun n => v n/L n) atTop atTop) :
    Tendsto (fun n => tiltSize (L n) (v n)) atTop (𝓝 0) := by
  simpa [tiltSize,Pi.inv_apply] using (hv.inv_tendsto_atTop.sqrt.const_mul 2)

theorem base_ratio (h : Tendsto L atTop atTop)
    (hv : Tendsto (fun n => v n/L n) atTop atTop) :
    Tendsto (fun n => base (L n) (v n) / √(L n)) atTop (𝓝 1) := by
  have h1 := (level_ratio h).div (tendsto_const_nhds.sub (tilt_zero hv))
    (by norm_num : (1:ℝ)-0 ≠ 0)
  have h2 := h1.sqrt
  rw [sub_zero,div_one,sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [h.eventually (eventually_ge_atTop 2),
    (tilt_zero hv).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hc
  have hl : 1 ≤ L n := by linarith
  have hh : 1 ≤ L n ^ 16 := one_le_pow₀ hl
  have hp : 0 ≤ level (L n) (L n^16) := by
    unfold level
    linarith [log_nonneg hl,log_nonneg hh]
  have hc' : 0 < 1-tiltSize (L n) (v n) := sub_pos.mpr hc
  rw [Pi.div_apply,div_right_comm,Real.sqrt_div (div_nonneg hp hc'.le)]
  rfl

theorem slack_ratio (ha : 0 < a) (A : ℝ) (h : Tendsto L atTop atTop)
    (hv : Tendsto (fun n => v n/L n) atTop atTop) :
    Tendsto (fun n => slack a A (L n) (v n) / √(L n)) atTop (𝓝 0) := by
  have hv' : Tendsto v atTop atTop := by
    refine (hv.atTop_mul_atTop₀ h).congr' ?_
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hk : Tendsto (fun n => (mesh (L n):ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun n => Nat.le_ceil (L n^4))
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp h)
  have hr : Tendsto (fun n => 2*A/(mesh (L n)*a) + 1/v n) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := 2*A)).div_atTop (hk.atTop_mul_const ha)
    simpa using h1.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hv')
  have ht := level_ratio h
  have h1 := hr.sqrt.mul (ht.const_mul 2).sqrt
  have h2 := ((ht.const_mul 2).div_const 3).mul (tilt_zero hv)
  have h3 := (h1.add (h2.div_const 2)).const_mul 4
  simp only [Real.sqrt_zero,zero_mul,mul_zero,zero_div,add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h.eventually (eventually_ge_atTop 2),hv'.eventually
    (eventually_gt_atTop 0)] with n hn hvn
  have hl : 1 ≤ L n := by linarith
  have hh : 1 ≤ L n ^ 16 := one_le_pow₀ hl
  have hp : 0 ≤ level (L n) (L n^16) := by
    unfold level
    linarith [log_nonneg hl,log_nonneg hh]
  have hl' : 0 < L n := by linarith
  unfold slack shift tiltSize
  rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg (by norm_num) hp),
    Real.sqrt_div hl'.le]
  have hs := Real.sq_sqrt hl'.le
  field_simp
  ring_nf
  simp [hs,mul_comm]

theorem threshold_ratio (ha : 0 < a) (A : ℝ) (h : Tendsto L atTop atTop)
    (hv : Tendsto (fun n => v n/L n) atTop atTop) :
    Tendsto (fun n => threshold a A (L n) (v n) / L n) atTop (𝓝 1) := by
  have ht := ((base_ratio h hv).add ((slack_ratio ha A h hv).const_mul 2)).pow 2
  simp only [mul_zero,add_zero,one_pow] at ht
  refine ht.congr' ?_
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with n hn
  rw [← mul_div_assoc,← add_div,div_pow,Real.sq_sqrt hn]
  rfl

private theorem catalogue_size {L d w b : ℝ} (hl : 1024^2 ≤ L) (hw : 0 < w)
    (he : d*exp (L/2)*w*L^(1/3:ℝ) = 1) (hb : b^2 ≤ 4*L) :
    12*(mesh L:ℝ)^2/w ≤ d*exp (L/2)*L^16 ∧
    (8*(⌈L⌉₊:ℝ)^2*(mesh L:ℝ)^3/w)*b^2 ≤ d*exp (L/2)*L^16 := by
  have hl1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hk : (mesh L:ℝ) ≤ 2*L^4 := by
    unfold mesh
    linarith [Nat.ceil_lt_add_one (show 0 ≤ L^4 by positivity),one_le_pow₀ (n:=4) hl1]
  have hn : (⌈L⌉₊:ℝ) ≤ 2*L := by linarith [Nat.ceil_lt_add_one hp.le]
  have hr : 1024*L^(1/3:ℝ) ≤ L := by
    have h1 : L^(1/3:ℝ) ≤ √L := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le hl1 (by norm_num)
    have h2 : 1024 ≤ √L := le_sqrt_of_sq_le hl
    exact (mul_le_mul h2 h1 (by positivity) (by positivity)).trans_eq (by rw [← sq,sq_sqrt hp.le])
  have hh : 1024*L^15/w ≤ d*exp (L/2)*L^16 := by
    rw [div_le_iff₀ hw]
    apply le_of_mul_le_mul_right _ (show 0 < L^(1/3:ℝ) by positivity)
    calc
      _ = 1024*L^(1/3:ℝ)*L^15 := by ring
      _ ≤ L*L^15 := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = (d*exp (L/2)*w*L^(1/3:ℝ))*L^16 := by rw [he]; ring
      _ = _ := by ring
  constructor
  · refine le_trans (div_le_div_of_nonneg_right ?_ hw.le) hh
    calc
      _ ≤ 12*(2*L^4)^2 := by gcongr
      _ = 48*L^8 := by ring
      _ ≤ 1024*L^15 := mul_le_mul (by norm_num)
        (pow_le_pow_right₀ hl1 (by decide : 8 ≤ 15)) (by positivity) (by norm_num)
  rw [div_mul_eq_mul_div]
  refine le_trans (div_le_div_of_nonneg_right ?_ hw.le) hh
  calc
    _ ≤ 8*(2*L)^2*(2*L^4)^3*(4*L) := by gcongr
    _ = _ := by ring

private theorem lengths {L d w : ℝ} (hl : 1 < L) (hd : 0 < d) (hw : 0 < w)
    (he : d*exp (L/2)*w*L^(1/3:ℝ) = 1) (hex : L^6 ≤ exp (L/2)) :
    w ≤ splitAt d L ∧ splitAt d L < 2^⌈L⌉₊*w := by
  have hl0 : 0 < L := by linarith
  have hr := one_le_rpow hl.le (by norm_num : (0:ℝ) ≤ 1/3)
  have hlr : L^(1/3:ℝ) ≤ L^6 := by
    exact (rpow_le_rpow_of_exponent_le hl.le (by norm_num : (1/3:ℝ) ≤ ((6:ℕ):ℝ))).trans_eq (rpow_natCast L 6)
  have h2 : exp (L/2) < (2:ℝ)^⌈L⌉₊ := by
    have hx : L/2 < (⌈L⌉₊:ℝ)*log 2 := by
      nlinarith [Nat.le_ceil L,Real.log_two_gt_d9]
    simpa [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)] using exp_lt_exp.mpr hx
  unfold splitAt
  rw [le_div_iff₀ (by positivity : 0 < d*L^6),div_lt_iff₀ (by positivity : 0 < d*L^6)]
  constructor
  · calc
      _ ≤ w*(d*exp (L/2)) := by gcongr
      _ = d*exp (L/2)*w := by ring
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hr).trans_eq he
  calc
    1 = d*exp (L/2)*w*L^(1/3:ℝ) := he.symm
    _ < d*2^⌈L⌉₊*w*L^(1/3:ℝ) := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 hd) hw) (by positivity)
    _ ≤ d*2^⌈L⌉₊*w*L^6 := mul_le_mul_of_nonneg_left hlr (by positivity)
    _ = _ := by ring

structure Ready (a A w L d v : ℝ) : Prop where
  width : 0 < w
  unit : w ≤ 1
  large : 2 ≤ L
  count : 0 < d
  grid : 4 ≤ mesh L
  overhead : 1 ≤ L^16
  tilt : tiltSize L v < 1
  support : splitAt d L ≤ 1
  cover : splitAt d L < 2^⌈L⌉₊*w
  window : 3*A*splitAt d L ≤ 1/2
  singles : 12*(mesh L:ℝ)^2/w ≤ d*exp (L/2)*L^16
  pairs : 8*(⌈L⌉₊:ℝ)^2*(mesh L:ℝ)^3/w * (base L v)^2 ≤ d*exp (L/2)*L^16
  mass_min : 1 ≤ v
  admissible : base L v / √v ≤ tiltSize L v
  rounding : slack a A L v ≤ base L v
  log_min : 1 ≤ 14*log L
  floor : L ≤ threshold a A L v

theorem Scales.ready (h : Scales w L d) (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ n in atTop, Ready a A (w n) (L n) (d n) (mass a w n) ∧
      14*log (L n) ≤ n*a*splitAt (d n) (L n)/2 := by
  have hL := h.gap_top
  have hv := h.mass_ratio ha
  have hu : Tendsto (fun n => splitAt (d n) (L n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (h.count_top.atTop_mul_atTop₀
      ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp hL))
  have hsmall : Tendsto (fun n => 3*A*splitAt (d n) (L n)) atTop (𝓝 0) := by
    simpa using hu.const_mul (3*A)
  have hlog := Real.tendsto_log_atTop.comp hL
  have hex := (Real.tendsto_exp_div_pow_atTop 6).comp
    (hL.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hbase := base_ratio hL hv
  filter_upwards [h.identity,hL.eventually (eventually_ge_atTop (1024^2)),
    h.count_top.eventually (eventually_gt_atTop 0),hv.eventually (eventually_ge_atTop 14),
    hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hlog.eventually (eventually_ge_atTop 1),hex.eventually (eventually_ge_atTop 64),
    (tilt_zero hv).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hbase.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    (slack_ratio ha A hL hv).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with n hid hl hd hm hu' hsmall' hlog' hex' hc hb hs
  have hl2 : 2 ≤ L n := by linarith only [hl]
  have hl1 : 1 ≤ L n := by linarith only [hl2]
  have hl0 : 0 < L n := by linarith only [hl2]
  have hroot := sqrt_pos.mpr hl0
  change 1 ≤ log (L n) at hlog'
  change 64 ≤ exp (L n/2)/(L n/2)^6 at hex'
  have hpow : L n^6 ≤ exp (L n/2) := by
    linarith only [(le_div_iff₀ (by positivity : 0 < (L n/2)^6)).mp hex']
  obtain ⟨hw,hw1,he⟩ := hid
  obtain ⟨hle,hcover⟩ := lengths (by linarith only [hl2]) hd hw he hpow
  have hmass : 14*L n ≤ mass a w n := (le_div_iff₀ hl0).mp hm
  have hv0 : 0 < mass a w n := by linarith only [hmass,hl2]
  have hupp : base (L n) (mass a w n) ≤ 2*√(L n) := ((div_lt_iff₀ hroot).mp hb).le
  have hb0 : 0 ≤ base (L n) (mass a w n) := sqrt_nonneg _
  have hsq : base (L n) (mass a w n)^2 ≤ 4*L n := by
    have := pow_le_pow_left₀ hb0 hupp 2
    rwa [mul_pow,sq_sqrt hl0.le,show (2:ℝ)^2 = 4 by norm_num] at this
  obtain ⟨hcs,hcp⟩ := catalogue_size hl hw he hsq
  have hH : 1 ≤ L n^16 := one_le_pow₀ hl1
  have hc0 : 0 ≤ tiltSize (L n) (mass a w n) := by unfold tiltSize; positivity
  have hbmin : √(L n) ≤ base (L n) (mass a w n) := by
    apply sqrt_le_sqrt
    rw [le_div_iff₀ (sub_pos.mpr hc)]
    linarith only [log_nonneg hl1,log_nonneg hH,mul_nonneg hl0.le hc0]
  have hs0 : 0 ≤ slack a A (L n) (mass a w n) := by
    have hlev : 0 < level (L n) (L n^16) := by
      unfold level; linarith only [hl0,log_nonneg hl1,log_nonneg hH]
    unfold slack shift
    positivity
  have hgrid : 4 ≤ mesh (L n) := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl2 4
    have : (4:ℝ) ≤ (mesh (L n):ℝ) := le_trans (by linarith only [h4]) (Nat.le_ceil _)
    exact_mod_cast this
  refine ⟨⟨hw,hw1,hl2,hd,hgrid,hH,hc,hu'.le,hcover,hsmall'.le,hcs,hcp,
    by linarith only [hl2,hmass],?_,by linarith only [(div_lt_iff₀ hroot).mp hs,hbmin],
    by linarith only [hlog'],?_⟩,?_⟩
  · unfold tiltSize
    rw [sqrt_div hl0.le,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hupp (sqrt_nonneg _)
  · unfold threshold
    exact (sq_sqrt hl0.le).symm.trans_le (pow_le_pow_left₀ hroot.le
      (hbmin.trans (le_add_of_nonneg_right (by positivity))) 2)
  · refine le_trans (by linarith only [hmass, log_le_sub_one_of_pos hl0] :
        14*log (L n) ≤ mass a w n) ?_
    unfold mass
    gcongr

end OracleCount.Penalised.Extreme.Fast
