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
    (x C : ℝ) :
    probability L r x o C =
      (wiener.prod wiener).real
        (capped (duration (lev L r) (offset L r x)) (lev L r) (offset L r x)
          (o / speed L r) (coeff L (lev L r) (speed L r) C)
          (border (offset L r x)) ((1/L^6)/speed L r)) := by
  have hp := hl.trans_le (lev_ge L hr)
  have hd := zero_lt_one.trans_le (speed_ge hl hr)
  have hy : 0 < max 1 (offset L r x) := zero_lt_one.trans_le (le_max_left ..)
  have ht : 0 < duration (lev L r) (offset L r x) := by unfold duration; positivity
  have he := transport hl hp hd (physical_width L (zero_lt_one.trans_le hr)) ht
    (div_nonneg ho hd.le) x C (border (offset L r x))
  rw [mul_div_cancel₀ _ hd.ne',raw_eq] at he
  exact he

/-- A cell of y^4 adjusted time units with y^3 trimmed from either side
has ample room at the minimum and a negligible relative trim. -/
theorem cell_limit {A y z G q : ℕ → ℝ}
    (ha : Tendsto A atTop atTop) (hy : Tendsto y atTop atTop)
    (ht : Tendsto (fun i => duration (A i) (y i)) atTop (𝓝 0))
    (hz : ∀ᶠ i in atTop, 0 ≤ z i) (hc : 0 < c) (hg : Tendsto G atTop (𝓝 c))
    (hq : ∀ᶠ i in atTop, q i ∈ Icc (1/(A i)^8) 1) :
    Tendsto (fun i => (wiener.prod wiener).real
      (capped (duration (A i) (y i)) (A i) (y i) (z i) (G i)
        (border (y i)) (q i)) / rare (y i)) atTop (𝓝 (16*cStar/c^2)) := by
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
    simp [T,B,duration,border,max_eq_right hi,max_eq_right hi',
      mul_div_cancel₀ _ (zero_lt_one.trans_le hi).ne']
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
  have hv : Tendsto (fun i => √(A i*T i)*√(8*y i)/B i) atTop (𝓝 0) := by
    have h := (tendsto_sqrt_atTop.comp hy).inv_tendsto_atTop.const_mul (√8)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [he,hy.eventually (eventually_gt_atTop 0)] with i hi hp
    change √8 * (√(y i))⁻¹ = _
    rw [hi.2.1,hi.2.2,show y i^4 = (y i^2)^2 by ring,sqrt_sq (sq_nonneg _),
      sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    rw [← Real.sqrt_div_self]
    field_simp
    <;> ring
  have hu : ∀ᶠ i in atTop, T i ≤ 1 := by
    filter_upwards [he,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi h
    exact hi.1.le.trans h.le
  have h := StationaryCutoff.averaged ha hy hs hc hg hB htpos
    (fun i => le_max_left 0 (z i)) hT hd hv hu hq
  refine h.congr' ?_
  filter_upwards [he,hz] with i hi hz'
  rw [hi.1,max_eq_right hz']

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
  have ht := StationaryRates.small hl hr hx hs
  refine ⟨ht,?_⟩
  obtain ⟨ha,_,hd⟩ := ratios hl hr
  have hy := offset_top hl hr hx
  have hpos := hl.eventually (eventually_gt_atTop 0)
  have ht' : Tendsto (fun i => duration (lev (L i) (r i)) (offset (L i) (r i) (x i)))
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
  have h := (cell_limit ha hy ht' hz hc (StationaryRates.coefficient hl hr hC) hq).mul
    (multiplier_one hd)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hpos,hr,ho] with i hi h ho'
  have hr' := zero_lt_one.trans_le h.1
  have hm : 0 < multiplier (L i) (r i) := exp_pos _
  rw [rescale hi h.1 ho']
  rw [StationaryRates.intensity (L i) (x i) hr',← div_div,div_mul_cancel₀ _ hm.ne']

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
