module
public import Penalised.FastStationaryRates
public import Penalised.FastStationaryCutoff
import Mathlib.Tactic

/-! Sharp probability for a growing-radius two-path Wiener cell. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryGrowing
open MeasureTheory ProbabilityTheory Filter Topology Real Set ScanBlocks StationaryClock
open StationaryRates OracleCount.Penalised.Local

variable {L x r o C : ℕ → ℝ} {s c : ℝ}

/-- The cell and border are in the original time and level coordinates. -/
def length (L r x : ℝ) :=
  speed L r * duration (lev L r) (offset L r x)

def margin (L r x : ℝ) :=
  StationaryClock.trim L (lev L r) (speed L r) (border (offset L r x))

def placed (L r x o C v u : ℝ) :=
  (wiener.prod wiener).real
    (capped (speed L r * duration (lev L r) v) L (x+u) o C
      (StationaryClock.trim L (lev L r) (speed L r) (border v)) (1/L^6))

def shifted (L r x o C u : ℝ) := placed L r x o C (offset L r x) u

def probability (L r x o C : ℝ) :=
  (wiener.prod wiener).real
    (capped (length L r x) L x o C (margin L r x) (1/L^6))

theorem original {L r : ℝ} (hl : 0 < L) (hr : 1 ≤ r) (x o C : ℝ) :
    ∃ ht : 0 < length L r x, probability L r x o C =
      (wiener.prod wiener).real (ScanCell.raw ht L x o C (margin L r x)) := by
  have hp := hl.trans_le (lev_ge L hr)
  have hd := zero_lt_one.trans_le (speed_ge hl hr)
  have hy : 0 < max 1 (offset L r x) := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨by unfold length duration; positivity,?_⟩
  rw [probability,raw_eq]

theorem rescale {L r : ℝ} (hl : 0 < L) (hr : 1 ≤ r) {o : ℝ} (ho : 0 ≤ o)
    (x C v u : ℝ) :
    placed L r x o C v u =
      (wiener.prod wiener).real
        (capped (duration (lev L r) v) (lev L r) (offset L r x+u)
          (o / speed L r) (coeff L (lev L r) (speed L r) C)
          (border v) ((1/L^6)/speed L r)) := by
  have hp := hl.trans_le (lev_ge L hr)
  have hd := zero_lt_one.trans_le (speed_ge hl hr)
  have hy : 0 < max 1 v := zero_lt_one.trans_le (le_max_left ..)
  have ht : 0 < duration (lev L r) v := by unfold duration; positivity
  have he := transport hl hp hd (physical_width L (zero_lt_one.trans_le hr)) ht
    (div_nonneg ho hd.le) (x+u) C (border v)
  rw [mul_div_cancel₀ o hd.ne',raw_eq] at he
  rw [show adjust L (lev L r) (x+u) = offset L r x + u by unfold offset adjust; ring] at he
  exact he

/-- A cell of y^4 adjusted time units with y^3 trimmed from either side
has ample room at the minimum and a negligible relative trim. -/
theorem cell_limit {A y z G q j : ℕ → ℝ}
    (ha : Tendsto A atTop atTop) (hy : Tendsto y atTop atTop)
    (hj : Tendsto j atTop atTop) (hj' : ∀ᶠ i in atTop, j i ≤ 2*y i)
    (ht : Tendsto (fun i => duration (A i) (y i)) atTop (𝓝 0))
    (hz : ∀ᶠ i in atTop, 0 ≤ z i) (hc : 0 < c) (hg : Tendsto G atTop (𝓝 c))
    (hq : ∀ᶠ i in atTop, q i ∈ Icc (1/(A i)^8) 1) :
    Tendsto (fun i => (wiener.prod wiener).real
      (capped (duration (A i) (y i)) (A i) (j i) (z i) (G i)
        (border (y i)) (q i)) / rare (j i)) atTop (𝓝 (16*cStar/c^2)) := by
  let T := fun i => duration (max 1 (A i)) (y i)
  let B := fun i => border (y i)
  have htpos (i : ℕ) : 0 < T i := by
    have h₁ : 0 < max 1 (A i) := zero_lt_one.trans_le (le_max_left ..)
    have h₂ : 0 < max 1 (y i) := zero_lt_one.trans_le (le_max_left ..)
    unfold T duration
    positivity
  have he : ∀ᶠ i in atTop, T i = duration (A i) (y i) ∧
      A i*T i = y i^4 ∧ B i = y i^3 := by
    filter_upwards [ha.eventually (eventually_ge_atTop 1),hy.eventually (eventually_ge_atTop 1)]
      with i hi hi'
    unfold T B duration border
    rw [max_eq_right hi,max_eq_right hi',mul_div_cancel₀ _ (zero_lt_one.trans_le hi).ne']
    exact ⟨rfl,rfl,rfl⟩
  have hs : Tendsto (fun i => y i/A i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_ <;>
      filter_upwards [ha.eventually (eventually_gt_atTop 0),hy.eventually (eventually_ge_atTop 1)]
        with i hi hi'
    · exact div_nonneg (zero_le_one.trans hi') hi.le
    rw [duration,max_eq_right hi']
    exact div_le_div_of_nonneg_right (le_self_pow₀ hi' (by decide : (4:ℕ) ≠ 0)) hi.le
  have hB : Tendsto B atTop atTop :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hy).congr'
      (he.mono fun _ h => h.2.2.symm)
  have hT : Tendsto (fun i => A i*T i) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hy).congr'
      (he.mono fun _ h => h.2.1.symm)
  have hd : Tendsto (fun i => B i/(A i*T i)) atTop (𝓝 0) := by
    refine hy.inv_tendsto_atTop.congr' ?_
    filter_upwards [he,hy.eventually (eventually_gt_atTop 0)] with i hi hp
    rw [Pi.inv_apply,hi.2.1,hi.2.2]
    field_simp
  have hv : Tendsto (fun i => √(A i*T i)*√(16*y i)/B i) atTop (𝓝 0) := by
    have h := (tendsto_sqrt_atTop.comp hy).inv_tendsto_atTop.const_mul (√16)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [he,hy.eventually (eventually_gt_atTop 0)] with i hi hp
    change √16 * (√(y i))⁻¹ = _
    rw [hi.2.1,hi.2.2,show y i^4 = (y i^2)^2 by ring,sqrt_sq (sq_nonneg _),
      sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
    rw [← Real.sqrt_div_self]
    field_simp
    <;> ring
  have hu : ∀ᶠ i in atTop, T i ≤ 1 := by
    filter_upwards [he,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi h
    exact hi.1.le.trans h.le
  have hs' : Tendsto (fun i => j i/A i) atTop (𝓝 0) := by
    have h := hs.const_mul 2
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [ha.eventually (eventually_gt_atTop 0),hj.eventually
        (eventually_gt_atTop 0)] with i hi hi'
      exact (div_pos hi' hi).le
    filter_upwards [ha.eventually (eventually_gt_atTop 0),hj'] with i hi hi'
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hi' hi.le
  have hv' : Tendsto (fun i => √(A i*T i)*√(8*(j i))/B i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
    · filter_upwards [hB.eventually (eventually_gt_atTop 0)] with i hi
      positivity
    filter_upwards [hB.eventually (eventually_gt_atTop 0),
      hj'] with i hi hi'
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by linarith only [hi'])) (sqrt_nonneg _)) hi.le
  have h := StationaryCutoff.averaged ha hj hs' hc hg hB htpos
    (fun i => le_max_left 0 (z i)) hT hd hv' hu hq
  refine h.congr' ?_
  filter_upwards [he,hz] with i hi hz'
  rw [hi.1,max_eq_right hz']

/-- The cell clock v may be chosen independently of the price. -/
theorem shared {v : ℕ → ℝ} (u : ℝ) (hl : Tendsto L atTop atTop) (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hx : Tendsto (fun i => r i * rare (x i)) atTop (𝓝 0))
    (hv : Tendsto v atTop atTop)
    (hle : ∀ᶠ i in atTop, offset (L i) (r i) (x i)+u ≤ 2*v i)
    (ht : Tendsto (fun i => speed (L i) (r i) * duration (lev (L i) (r i)) (v i))
      atTop (𝓝 0))
    (ho : ∀ᶠ i in atTop, 0 ≤ o i) (hc : 0 < c)
    (hC : Tendsto (fun i => C i*√(r i)) atTop (𝓝 c)) :
    Tendsto (fun i => placed (L i) (r i) (x i) (o i) (C i) (v i) u / (r i * rare (x i)))
      atTop (𝓝 (16*cStar/c^2 * rare u)) := by
  obtain ⟨ha,_,hd⟩ := ratios hl hr
  have hy := offset_top hl hr hx
  have hj : Tendsto (fun i => offset (L i) (r i) (x i)+u) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hy.eventually (eventually_ge_atTop (b-u))] with i hi
    linarith
  have hpos := hl.eventually (eventually_gt_atTop 0)
  have ht' : Tendsto (fun i => duration (lev (L i) (r i)) (v i))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_ <;>
      filter_upwards [hpos,hr] with i hi h <;>
      have hp := hi.trans_le (lev_ge _ h.1)
    · unfold duration
      positivity
    exact le_mul_of_one_le_left (by unfold duration; positivity) (speed_ge hi h.1)
  have hz : ∀ᶠ i in atTop, 0 ≤ o i/speed (L i) (r i) := by
    filter_upwards [ho,hr,hpos] with i hi h hp
    exact div_nonneg hi (zero_le_one.trans (speed_ge hp h.1))
  have hq : ∀ᶠ i in atTop, (1/(L i)^6)/speed (L i) (r i) ∈
      Icc (1/(lev (L i) (r i))^8) 1 := by
    filter_upwards [hr,hl.eventually (eventually_ge_atTop 1)] with i hi hp
    exact StationaryRates.cutoff hp hi
  have h := (cell_limit ha hv hj hle ht' hz hc (StationaryRates.coefficient hl hr hC) hq).mul
    (multiplier_one hd)
  have hu := h.mul_const (rare u)
  rw [mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [hpos,hr,ho] with i hi h ho'
  have hr' := zero_lt_one.trans_le h.1
  have hm : 0 < multiplier (L i) (r i) := exp_pos _
  have h₁ : 0 < rare u := exp_pos _
  have h₂ : 0 < rare (x i) := exp_pos _
  have hadd (v : ℝ) : rare (v+u) = rare v * rare u := by
    unfold rare
    rw [← exp_add]
    congr 1
    ring
  rw [rescale hi h.1 ho',hadd,StationaryRates.intensity (L i) (x i) hr']
  field_simp
  <;> ring

/-- All fixed positive and negative shifts use the very same physical cell and trim. -/
theorem surcharge (u : ℝ) (hl : Tendsto L atTop atTop) (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hx : Tendsto (fun i => r i * rare (x i)) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, x i ≤ 2*log (L i)+s)
    (ho : ∀ᶠ i in atTop, 0 ≤ o i) (hc : 0 < c)
    (hC : Tendsto (fun i => C i*√(r i)) atTop (𝓝 c)) :
    Tendsto (fun i => length (L i) (r i) (x i)) atTop (𝓝 0) ∧
    Tendsto (fun i => shifted (L i) (r i) (x i) (o i) (C i) u / (r i * rare (x i)))
      atTop (𝓝 (16*cStar/c^2 * rare u)) := by
  have ht := StationaryRates.small hl hr hx hs
  refine ⟨ht,shared u hl hr hx (offset_top hl hr hx) ?_ ht ho hc hC⟩
  filter_upwards [(offset_top hl hr hx).eventually (eventually_ge_atTop u)] with i hi
  linarith

theorem antitone (L r x o C : ℝ) : Antitone (shifted L r x o C) := by
  intro u v huv
  unfold shifted placed
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro p ⟨t,ht,hb,d,hd,h⟩
  refine ⟨t,ht,hb,d,hd,?_⟩
  unfold ScanBlocks.threshold at h ⊢
  linarith only [h,huv]

/-- Unbounded positive shifts have negligible probability on the same
cell. No rate of divergence or upper bound on the shift is needed. -/
theorem escape {v : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hx : Tendsto (fun i => r i * rare (x i)) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, x i ≤ 2*log (L i)+s)
    (ho : ∀ᶠ i in atTop, 0 ≤ o i) (hc : 0 < c)
    (hC : Tendsto (fun i => C i*√(r i)) atTop (𝓝 c))
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun i => shifted (L i) (r i) (x i) (o i) (C i) (v i) / (r i * rare (x i)))
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [hr] with i hi
    exact hb.trans_le (div_nonneg measureReal_nonneg
      (mul_nonneg (zero_le_one.trans hi.1) (exp_pos _).le))
  intro b hb
  have h := (rare_limit hv).const_mul (16*cStar/c^2)
  rw [mul_zero] at h
  obtain ⟨j,hj⟩ := (h.eventually (gt_mem_nhds hb)).exists
  have ht := (surcharge (v j) hl hr hx hs ho hc hC).2
  filter_upwards [hr,hv.eventually (eventually_ge_atTop (v j)),
    ht.eventually (gt_mem_nhds hj)] with i hi hle hi'
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (antitone (L i) (r i) (x i) (o i) (C i) hle)
    (mul_nonneg (zero_le_one.trans hi.1) (exp_pos _).le)) hi'

/-- The sharp averaged probability per cell, with no fixed upper bound
on the local bin length. The cell itself shrinks on the observation tile. -/
theorem growing (hl : Tendsto L atTop atTop) (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hx : Tendsto (fun i => r i * rare (x i)) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, x i ≤ 2*log (L i)+s)
    (ho : ∀ᶠ i in atTop, 0 ≤ o i) (hc : 0 < c)
    (hC : Tendsto (fun i => C i*√(r i)) atTop (𝓝 c)) :
    Tendsto (fun i => length (L i) (r i) (x i)) atTop (𝓝 0) ∧
    Tendsto (fun i => probability (L i) (r i) (x i) (o i) (C i) / (r i * rare (x i)))
      atTop (𝓝 (16*cStar/c^2)) := by
  have h := surcharge 0 hl hr hx hs ho hc hC
  have hz : rare 0 = 1 := by simp [rare]
  simpa only [shifted,placed,length,margin,probability,add_zero,hz,mul_one] using h

/-- Substituting the nominal drift 2 sqrt(6/r) gives the original sharp
constant after normalising by the local radius. -/
theorem price {p : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hr' : Tendsto (fun i => r i/L i) atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 s)) (ho : ∀ᶠ i in atTop, 0 ≤ o i)
    (hC : Tendsto (fun i => C i*√(r i)) atTop (𝓝 (2*√6))) :
    Tendsto (fun i => L i * (probability (L i) (r i) (2*log (L i)+p i) (o i) (C i) / r i))
      atTop (𝓝 (rare s * (1/(3*√(2*π))))) := by
  have he : Tendsto (fun i => rare (p i)) atTop (𝓝 (rare s)) :=
    (hp.neg.div_const 2).rexp
  have hx : Tendsto (fun i => r i * rare (2*log (L i)+p i)) atTop (𝓝 0) := by
    have h := hr'.mul he
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    unfold rare
    rw [show -(2*log (L i)+p i)/2 = -log (L i)+ -p i/2 by ring,exp_add,exp_neg,exp_log hi]
    ring
  have hu : ∀ᶠ i in atTop, 2*log (L i)+p i ≤ 2*log (L i)+(s+1) := by
    filter_upwards [hp.eventually (gt_mem_nhds (lt_add_one s))] with i hi
    exact add_le_add le_rfl hi.le
  have hk : 16*cStar/(2*√6)^2 = 1/(3*√(2*π)) := by
    simpa only [mul_one,one_pow] using ScanBlocks.interior_coeff
      (by positivity : (0:ℝ) < √6) (by norm_num : (0:ℝ) < 1)
      (by rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 6)];norm_num)
  have h := (growing (c:=2*√6) (C:=C) hl hr hx hu ho (by positivity) hC).2
  rw [hk] at h
  refine ScanPin.price_scale hl hp ?_
  simpa only [div_div] using h

end OracleCount.Penalised.Extreme.Fast.StationaryGrowing
