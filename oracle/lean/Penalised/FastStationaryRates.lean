module
public import Penalised.FastStationaryClock
import Mathlib.Tactic

/-! The local level shift preserves the physical minimum duration and the price. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryRates
open Real Filter Topology Set Asymptotics ScanBlocks StationaryClock

def lev (L r : ℝ) := L + 2*log r
def delta (L r : ℝ) := log (lev L r) - log L
def speed (L r : ℝ) := r * exp (delta L r / 3)
def offset (L r x : ℝ) := adjust L (lev L r) x
def multiplier (L r : ℝ) := exp (5/6 * delta L r)

section Algebra

variable {L r : ℝ}

theorem lev_ge (L : ℝ) (hr : 1 ≤ r) : L ≤ lev L r :=
  le_add_of_nonneg_right (mul_nonneg zero_le_two (log_nonneg hr))

theorem delta_nn (hl : 0 < L) (hr : 1 ≤ r) : 0 ≤ delta L r :=
  sub_nonneg.mpr (log_le_log hl (lev_ge L hr))

theorem speed_ge (hl : 0 < L) (hr : 1 ≤ r) : 1 ≤ speed L r :=
  hr.trans (le_mul_of_one_le_right (zero_le_one.trans hr)
    (one_le_exp_iff.mpr (div_nonneg (delta_nn hl hr) (by norm_num))))

theorem physical_width (L : ℝ) (hr : 0 < r) :
    speed L r * width (lev L r) = width L := by
  unfold speed delta width lev
  conv_lhs => lhs; lhs; rw [← exp_log hr]
  rw [← exp_add,← exp_add]
  congr 1
  ring

theorem intensity (L x : ℝ) (hr : 0 < r) :
    rare (offset L r x) = r * rare x * multiplier L r := by
  unfold offset adjust multiplier delta lev rare
  conv_rhs => lhs; lhs; rw [← exp_log hr]
  rw [← exp_add,← exp_add]
  congr 1
  ring

theorem cutoff (hl : 1 ≤ L) (hr : r ∈ Icc 1 L) :
    (1/L^6)/speed L r ∈ Icc (1/(lev L r)^8) 1 := by
  have hp := zero_lt_one.trans_le hl
  have ha := lev_ge L hr.1
  have hd := speed_ge hp hr.1
  have hu : speed L r ≤ (lev L r)^2 := by
    have hb : exp (delta L r / 3) ≤ lev L r := by
      refine (exp_le_exp.mpr ?_).trans_eq (exp_log (hp.trans_le ha))
      unfold delta
      linarith [log_nonneg hl,log_nonneg (hl.trans ha)]
    rw [sq]
    exact mul_le_mul (hr.2.trans ha) hb (exp_pos _).le (hp.trans_le ha).le
  rw [div_div]
  constructor
  · have := zero_lt_one.trans_le hd
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have h := mul_le_mul (pow_le_pow_left₀ hp.le ha 6) hu this.le
      (pow_nonneg (hp.trans_le ha).le 6)
    rw [← pow_add] at h
    exact h
  have hpow : 1 ≤ L^6 := one_le_pow₀ hl
  exact div_le_self zero_le_one
    (hpow.trans (le_mul_of_one_le_right (zero_le_one.trans hpow) hd))

/-- The physical cell fits in any fixed positive tile, including when the
offset above the transition tends to infinity arbitrarily slowly. -/
theorem duration_bound (hl : 0 < L) (hr : 1 ≤ r) {x s : ℝ}
    (hx : x ≤ 2*log L+s) :
    speed L r / lev L r ≤ exp (s/2) * rare (offset L r x) := by
  have ha := lev_ge L hr
  have hD := delta_nn hl hr
  refine (div_le_div_of_nonneg_left (zero_le_one.trans (speed_ge hl hr)) hl ha).trans ?_
  unfold speed rare
  conv_lhs =>
    lhs; lhs; rw [← exp_log (zero_lt_one.trans_le hr)]
  rw [← exp_add,← exp_add]
  conv_lhs => rhs; rw [← exp_log hl]
  rw [← exp_sub,exp_le_exp]
  unfold offset adjust delta lev
  unfold delta lev at hD
  linarith only [hD,hx]

end Algebra

variable {L r x C : ℕ → ℝ} {c s : ℝ}

theorem ratios (hl : Tendsto L atTop atTop)
    (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i)) :
    Tendsto (fun i => lev (L i) (r i)) atTop atTop ∧
    Tendsto (fun i => lev (L i) (r i)/L i) atTop (𝓝 1) ∧
    Tendsto (fun i => delta (L i) (r i)) atTop (𝓝 0) := by
  have hg : Tendsto (fun i => log (L i)/L i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hu := (hg.const_mul 2).const_add 1
  rw [mul_zero,add_zero] at hu
  have ht : Tendsto (fun i => lev (L i) (r i)/L i) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_ <;>
      filter_upwards [hr,hl.eventually (eventually_gt_atTop 0)] with i hi hp
    · rw [le_div_iff₀ hp,one_mul]
      exact lev_ge _ hi.1
    rw [lev,add_div,div_self hp.ne',mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le hi.1) hi.2) hp.le)
      zero_le_two)
  refine ⟨tendsto_atTop_mono' _ (hr.mono fun _ hi => lev_ge _ hi.1) hl,ht,?_⟩
  have hlog := ht.log one_ne_zero
  rw [log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [hr,hl.eventually (eventually_gt_atTop 0)] with i hi hp
  exact log_div (hp.trans_le (lev_ge _ hi.1)).ne' hp.ne'

theorem multiplier_one (hd : Tendsto (fun i => delta (L i) (r i)) atTop (𝓝 0)) :
    Tendsto (fun i => multiplier (L i) (r i)) atTop (𝓝 1) := by
  have h := (hd.const_mul (5/6:ℝ)).rexp
  rw [mul_zero,exp_zero] at h
  exact h

theorem coefficient (hl : Tendsto L atTop atTop)
    (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hc : Tendsto (fun i => C i*√(r i)) atTop (𝓝 c)) :
    Tendsto (fun i => coeff (L i) (lev (L i) (r i)) (speed (L i) (r i)) (C i))
      atTop (𝓝 c) := by
  obtain ⟨_,ha,hd⟩ := ratios hl hr
  have he := (hd.div_const 3).rexp.sqrt
  rw [zero_div,exp_zero,sqrt_one] at he
  have hz := ha.sqrt
  rw [sqrt_one] at hz
  have h := (hc.mul he).div hz one_ne_zero
  rw [mul_one,div_one] at h
  refine h.congr' ?_
  filter_upwards [hr,hl.eventually (eventually_gt_atTop 0)] with i hi hp
  have hp' := hp.trans_le (lev_ge _ hi.1)
  have hr' := zero_lt_one.trans_le hi.1
  simp only [Pi.div_apply]
  rw [coeff,speed,sqrt_mul hr'.le,sqrt_div hp'.le]
  have := sqrt_pos.mpr hp
  field_simp
  <;> ring

theorem offset_top (hl : Tendsto L atTop atTop)
    (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hx : Tendsto (fun i => r i * rare (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => offset (L i) (r i) (x i)) atTop atTop := by
  have h := hx.mul (multiplier_one (ratios hl hr).2.2)
  rw [zero_mul] at h
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hr,h.eventually (gt_mem_nhds (show 0 < rare b from exp_pos _))]
    with i hi hb
  rw [← intensity (L i) (x i) (zero_lt_one.trans_le hi.1)] at hb
  unfold rare at hb
  linarith only [exp_lt_exp.mp hb]

theorem tail_zero {y : ℕ → ℝ} (hy : Tendsto y atTop atTop) :
    Tendsto (fun i => rare (y i) * (y i)^4) atTop (𝓝 0) := by
  have h := ((Real.tendsto_exp_div_pow_atTop 4).comp
    (hy.atTop_div_const (by norm_num : (0:ℝ) < 2))).inv_tendsto_atTop.const_mul (2^4:ℝ)
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  change (2:ℝ)^4 * (exp (y i/2)/(y i/2)^4)⁻¹ = _
  rw [rare,neg_div,exp_neg,inv_div]
  ring

/-- The adjusted coordinate y determines both the cell and the trim.
For y large these are y^4/A and y^3 in rescaled time and level units. -/
def duration (A y : ℝ) := (max 1 y)^4 / A
def border (y : ℝ) := (max 1 y)^3

theorem small (hl : Tendsto L atTop atTop) (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hx : Tendsto (fun i => r i * rare (x i)) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, x i ≤ 2*log (L i)+s) :
    Tendsto (fun i => speed (L i) (r i) *
      duration (lev (L i) (r i)) (offset (L i) (r i) (x i))) atTop (𝓝 0) := by
  have hy := offset_top hl hr hx
  have ht := (tail_zero hy).const_mul (exp (s/2))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hl.eventually (eventually_gt_atTop 0),hr] with i hi h
    have hp := hi.trans_le (lev_ge _ h.1)
    have := zero_lt_one.trans_le (speed_ge hi h.1)
    unfold duration
    positivity
  filter_upwards [hl.eventually (eventually_gt_atTop 0),hr,hs,
    hy.eventually (eventually_ge_atTop 1)] with i hi h hb hy'
  rw [duration,max_eq_right hy']
  rw [← mul_assoc (exp (s/2))]
  convert mul_le_mul_of_nonneg_right (duration_bound hi h.1 hb)
    (by positivity : 0 ≤ offset (L i) (r i) (x i) ^ 4) using 1
  <;> ring

end OracleCount.Penalised.Extreme.Fast.StationaryRates
