module
public import Penalised.FastStationaryGiven
import Mathlib.Tactic

/-! Conditional upper bound at all positions and a sharp limit away from both trims. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryConditional
open MeasureTheory Filter Topology Set Real ScanBlocks StationaryClock StationaryRates
open ScanRebuild ScanRescale ScanMarkScale ScanTrim

variable {L r x C T B o : ℕ → ℝ} {c : ℝ} {m : ℕ → Mark}

/-- Use the mark on the adjusted cell. Stretch it to give the three
conditioning values on the actual cell. -/
def probability (L r x o C T B : ℝ) (m : Mark) :=
  law2.real (ScanCell.given (speed L r*T) L x o C
    (StationaryClock.trim L (lev L r) (speed L r) B) (stretch (speed L r) m))

theorem rescale {L r T o : ℝ} {m : Mark} (hl : 0 < L) (hr : 1 ≤ r)
    (ho : 0 ≤ o) (hz : m.2.2 ∈ Icc 0 T) (x C B : ℝ) :
    probability L r x o C T B m =
      law2.real (StationaryGiven.clipped T (lev L r) (offset L r x) (o/speed L r)
        (coeff L (lev L r) (speed L r) C) B ((1/L^6)/speed L r) m) := by
  have hd := zero_lt_one.trans_le (speed_ge hl hr)
  have h := StationaryGiven.transport hl (hl.trans_le (lev_ge L hr)) hd
    (physical_width L (zero_lt_one.trans_le hr)) hz (div_nonneg ho hd.le) x C B
  rw [mul_div_cancel₀ o hd.ne'] at h
  exact h

private theorem sandwich {P F E M : ℕ → ℝ} {k : ℝ}
    (he : Tendsto E atTop (𝓝 0)) (hm : Tendsto M atTop (𝓝 1))
    (hp : ∀ᶠ i in atTop, 0 ≤ M i)
    (h : ∀ᶠ i in atTop, P i ∈ Icc ((F i-E i)*M i) ((F i+E i)*M i)) :
    ((∀ b > k, ∀ᶠ i in atTop, F i < b) → ∀ b > k, ∀ᶠ i in atTop, P i < b) ∧
    (Tendsto F atTop (𝓝 k) → Tendsto P atTop (𝓝 k)) := by
  constructor
  · intro hu b hb
    obtain ⟨a,ha,hb'⟩ := exists_between hb
    have ht := (he.const_add a).mul hm
    rw [add_zero,mul_one] at ht
    filter_upwards [hu a ha,h,hp,ht.eventually (gt_mem_nhds hb')] with i hi hj hv ht'
    exact lt_of_le_of_lt (hj.2.trans
      (mul_le_mul_of_nonneg_right (add_le_add hi.le le_rfl) hv)) ht'
  intro hf
  have h₁ := (hf.sub he).mul hm
  have h₂ := (hf.add he).mul hm
  rw [sub_zero,mul_one] at h₁
  rw [add_zero,mul_one] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ (h.mono fun _ hi => hi.1)
    (h.mono fun _ hi => hi.2)

/-- T and B denote duration and trim on the adjusted clock. The terminal
height, minimum and minimising time may all move with the sample index. -/
theorem estimates (hl : Tendsto L atTop atTop)
    (hr : ∀ᶠ i in atTop, r i ∈ Icc 1 (L i))
    (hx : Tendsto (fun i => r i*rare (x i)) atTop (𝓝 0))
    (hs : Tendsto (fun i => offset (L i) (r i) (x i) / lev (L i) (r i)) atTop (𝓝 0))
    (hc : 0 < c) (hC : Tendsto (fun i => C i*√(r i)) atTop (𝓝 c))
    (ht : ∀ᶠ i in atTop, T i ≤ 1) (hb : Tendsto B atTop atTop)
    (ho : ∀ᶠ i in atTop, 0 ≤ o i)
    (hz : ∀ᶠ i in atTop, (m i).2.2 ∈ Icc 0 (T i))
    (hv : Tendsto (fun i => ‖scaledEnds (lev (L i) (r i)) 0 (m i).1 (m i).2.1‖ / B i)
      atTop (𝓝 0)) :
    let P := fun i => probability (L i) (r i) (x i) (o i) (C i) (T i) (B i) (m i) /
      (r i * rare (x i))
    (∀ b > 16*cStar/c^2, ∀ᶠ i in atTop, P i < b) ∧
    (Tendsto (fun i => lev (L i) (r i)*(m i).2.2 - B i) atTop atTop →
     Tendsto (fun i => lev (L i) (r i)*(T i-(m i).2.2) - B i) atTop atTop →
     Tendsto P atTop (𝓝 (16*cStar/c^2))) := by
  intro P
  let A := fun i => lev (L i) (r i)
  let Y := fun i => offset (L i) (r i) (x i)
  let D := fun i => speed (L i) (r i)
  let G := fun i => coeff (L i) (A i) (D i) (C i)
  let z := fun i => o i/D i + (m i).2.2
  let S := fun i => A i*(m i).2.2
  let R := fun i => A i*(T i-(m i).2.2)
  let v := fun i => scaledEnds (A i) 0 (m i).1 (m i).2.1
  let M := fun i => multiplier (L i) (r i)
  let F := fun i => ScanCore.prob (A i) (Y i) (z i) (G i) (S i) (R i) (v i) (B i) / rare (Y i)
  let E := fun i => 8*scanConst*A i^8*kernel (ScanBlocks.threshold (A i) (Y i) 0) / rare (Y i)
  have ha : Tendsto A atTop atTop := (ratios hl hr).1
  have hy : Tendsto Y atTop atTop := offset_top hl hr hx
  have hg : Tendsto G atTop (𝓝 c) := StationaryRates.coefficient hl hr hC
  have hE : Tendsto E atTop (𝓝 0) := StationaryCutoff.negligible ha hs
  have hM : Tendsto M atTop (𝓝 1) := multiplier_one (ratios hl hr).2.2
  have hm (i) : 0 < M i := exp_pos _
  have hpos := hl.eventually (eventually_ge_atTop 1)
  have hz' : ∀ᶠ i in atTop, 0 ≤ S i ∧ S i ≤ A i*z i := by
    filter_upwards [hr,ho,hz,hpos] with i hi hi' hj hk
    have hp := zero_lt_one.trans_le hk
    have hd : 0 < D i := zero_lt_one.trans_le (speed_ge hp hi.1)
    have hp' : 0 < A i := hp.trans_le (lev_ge _ hi.1)
    exact ⟨mul_nonneg hp'.le hj.1,mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (div_nonneg hi' hd.le)) hp'.le⟩
  have hbr : ∀ᶠ i in atTop, P i ∈ Icc ((F i-E i)*M i) ((F i+E i)*M i) := by
    filter_upwards [hr,hpos,ho,ht,hz,hg.eventually (lt_mem_nhds hc),
      hb.eventually (eventually_ge_atTop 0),ScanCapped.large ha hs 0] with i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hp := zero_lt_one.trans_le h₁
    have hd : 0 < D i := zero_lt_one.trans_le (speed_ge hp hi.1)
    have hi' := zero_lt_one.trans_le hi.1
    have h := StationaryGiven.bracket (h₁.trans (lev_ge _ hi.1)) h₃
      (div_nonneg h₂ hd.le) h₅.le (StationaryRates.cutoff h₁ hi) h₇.2 h₆ h₄
    have heq : P i =
        law2.real (StationaryGiven.clipped (T i) (A i) (Y i) (o i/D i) (G i) (B i)
          ((1/L i^6)/D i) (m i)) / rare (Y i) * M i := by
      unfold P
      rw [rescale hp hi.1 h₂ h₄]
      have he : rare (Y i) = r i * rare (x i) * M i := intensity _ _ hi'
      rw [he,← div_div _ (r i * rare (x i)) (M i),div_mul_cancel₀ _ (hm i).ne']
    rw [heq]
    unfold F E
    rw [← sub_div,← add_div]
    exact ⟨mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h.1 (exp_pos _).le) (hm i).le,
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h.2 (exp_pos _).le) (hm i).le⟩
  obtain ⟨hu,hi⟩ := sandwich (k:=16*cStar/c^2) hE hM
    (Eventually.of_forall fun i => (hm i).le) hbr
  refine ⟨hu (fun _ h => ScanCore.all_positions (S:=S) (T:=R) (v:=v) (L:=A) (z:=z)
    ha hy hs hc hg hb hz' hv h),?_⟩
  intro h₁ h₂
  have hmid := ScanCore.interior_of_half (S:=S) (T:=R) (v:=v) (L:=A) (z:=z) hb hv (hz'.mono fun _ h => h.2) (by
    filter_upwards [h₁.eventually (eventually_ge_atTop 0),h₂.eventually (eventually_ge_atTop 0),
      hb.eventually (eventually_ge_atTop 0)] with i hi hj hk
    change 0 ≤ S i - B i at hi
    change 0 ≤ R i - B i at hj
    constructor <;> linarith)
  exact hi (ScanCore.full_limit hmid ha hy hs hc hg hb (ScanCore.ends_small hb hv) h₁ h₂)

end OracleCount.Penalised.Extreme.Fast.StationaryConditional
