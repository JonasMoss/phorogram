import ScanCount.Reg
import ShortBins.Fit
import Penalised.FastLimit
import Mathlib.Tactic

/-! # The squared error of all partitions, with a price for short bins

The squared error of a partition is at most p times its number of short bins plus the excess of
the density over p on the long bins, for all prices p between half the maximum and P at once. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised Penalised.Extreme Penalised.Extreme.Fast
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K w : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {D : Bins}

/-- The bins of a chain as a finite set. -/
theorem Chain.bins (h : Chain w 0 1 l) (hw : 0 < w) : ∃ D : Bins, Valid w D ∧
    ∀ φ : ℝ × ℝ → ℝ, ∑ e ∈ D, φ e = ShortBins.total φ l := by
  obtain ⟨c, h1, h2⟩ := ShortBins.to_cuts h rfl
  exact ⟨BinNumber.cutBins c, CountCurve.wide_valid h1 hw, fun φ => by
    rw [(h1.cuts hw).sum φ]; exact h2 φ⟩

theorem total_one (l : List (ℝ × ℝ)) : ShortBins.total (fun _ => 1) l = l.length := by
  induction l with
  | nil => simp
  | cons e l ih => rw [ShortBins.total_cons, ih]; push_cast [List.length_cons]; ring

theorem Chain.bins_mem {D : Bins} (h : ∀ φ : ℝ × ℝ → ℝ, ∑ e ∈ D, φ e = ShortBins.total φ l) :
    ∀ e ∈ D, e ∈ l := by
  classical
  have h1 := h fun e => if e ∈ l then 0 else 1
  have h2 : ShortBins.total (fun e => if e ∈ l then (0:ℝ) else 1) l = 0 := by
    unfold ShortBins.total
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    simp [he]
  rw [h2, Finset.sum_eq_zero_iff_of_nonneg fun e _ => by split_ifs <;> norm_num] at h1
  intro e he
  by_contra hne
  simpa [hne] using h1 e he

theorem Reg.avg_mem (h : Reg f g c F K) {e : ℝ × ℝ} (h0 : 0 ≤ e.1) (h1 : e.1 < e.2) (h2 : e.2 ≤ 1) :
    c ≤ avg f e ∧ avg f e ≤ F := by
  obtain ⟨y, hy, e1⟩ := avg_exists h.dens.cont h1
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨h0.trans hy.1, hy.2.trans h2⟩
  rw [show avg f e = f y from e1]
  exact ⟨h.low y hy', h.high y hy'⟩

theorem Reg.slopes (h : Reg f g c F K) : Slopes f c F :=
  fun a b h0 hab h1 => by
    rcases hab.eq_or_lt with rfl | hab'
    · simp
    have h2 := h.avg_mem (e := (a, b)) h0 hab' h1
    have h3 := sub_pos.mpr hab'
    simp only [avg] at h2
    rw [le_div_iff₀ h3, div_le_iff₀ h3] at h2
    exact h2

/-- The score of a bin with weight its average is its squared error. -/
theorem Reg.score_noise (h : Reg f g c F K) (hn : 0 < n) {e : ℝ × ℝ} (h0 : 0 ≤ e.1) (h1 : e.1 < e.2)
    (h2 : e.2 ≤ 1) : avg f e * score (densLaw f) (Ico e.1 e.2) X^2 = n*ShortBins.noise f X e := by
  have hc := h.c_pos.trans_le (h.avg_mem h0 h1 h2).1
  have hw := sub_pos.mpr h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e1 : prim f e.2 - prim f e.1 = avg f e*(e.2-e.1) := by
    rw [avg, div_mul_cancel₀ _ hw.ne']
  have hm : mean (densLaw f) n (Ico e.1 e.2) = n*(avg f e*(e.2-e.1)) := by
    rw [mean, ShortBins.law_bin h.dens h0 h1.le h2, e1]
  have hc' := centered_eq h.dens hn X h0 h1.le h2
  rw [centered] at hc'
  rw [score, hc', hm, div_pow, Real.sq_sqrt (by positivity), ShortBins.noise]
  field_simp

/-- The number of bins per unit, (n/L)^(1/3) with L = 2 log(n^(-1/3)/w). -/
def dd (w : ℕ → ℝ) (n : ℕ) : ℝ := countScale (Fast.gap w) n
/-- Bins up to this width are short. -/
def cutoff (w : ℕ → ℝ) (n : ℕ) : ℝ := splitAt (dd w n) (Fast.gap w n)

/-- The charge of a bin at price p. -/
def charge (f : ℝ → ℝ) (u p : ℝ) (e : ℝ × ℝ) : ℝ := if e.2 - e.1 ≤ u then p else max (avg f e - p) 0

theorem dd_cube {w : ℕ → ℝ} (hL : 0 < Fast.gap w n) : (n:ℝ) = Fast.gap w n * dd w n^3 := by
  have h : 0 ≤ (n:ℝ)/Fast.gap w n := by positivity
  rw [dd, countScale, ← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num
  field_simp

private theorem halves {f : ℝ → ℝ} {F K : ℝ} (p : ℝ) (hp : F ≤ 2*p) {D : Bins}
    (h0 : ∀ e ∈ D, 0 ≤ avg f e ∧ avg f e ≤ F)
    (hadj : ∀ l t r, (l,t) ∈ D → (t,r) ∈ D → |avg f (l,t) - avg f (t,r)| ≤ K*(r-l)) :
    let za := fun e => min (avg f e) (2*p - avg f e)
    let zb := fun e => 2*max (avg f e - p) 0
    (∀ e ∈ D, 0 ≤ za e ∧ za e ≤ 2*F) ∧ (∀ e ∈ D, 0 ≤ zb e ∧ zb e ≤ 2*F) ∧
      AdjacentBound D za (2*K) ∧ AdjacentBound D zb (2*K) ∧ (∀ e, za e + zb e = avg f e) := by
  intro za zb
  refine ⟨fun e he => ?_, fun e he => ?_, fun l t r h1 h2 => ?_, fun l t r h1 h2 => ?_, fun e => ?_⟩
  · obtain ⟨a, b⟩ := h0 e he
    exact ⟨le_min a (by linarith), (min_le_left _ _).trans (by linarith)⟩
  · obtain ⟨a, b⟩ := h0 e he
    refine ⟨by positivity, ?_⟩
    have : max (avg f e - p) 0 ≤ F := max_le (by linarith) (by linarith)
    simp only [zb]; linarith
  · have h3 := abs_le.mp (hadj l t r h1 h2)
    have h4 := abs_min_sub_min_le_max (avg f (l,t)) (2*p - avg f (l,t)) (avg f (t,r)) (2*p - avg f (t,r))
    refine h4.trans (max_le ?_ ?_) <;> rw [abs_le] <;> constructor <;> linarith [abs_nonneg (avg f (l,t) - avg f (t,r)), abs_le.mpr h3]
  · have h3 := hadj l t r h1 h2
    have h4 := abs_max_sub_max_le_max (avg f (l,t) - p) 0 (avg f (t,r) - p) 0
    rw [sub_self, abs_zero, sub_sub_sub_cancel_right, max_eq_left (abs_nonneg (avg f (l,t) - avg f (t,r)))] at h4
    simp only [zb]
    rw [← mul_sub, abs_mul, abs_two]
    linarith
  · simp only [za, zb]
    rcases le_total (avg f e) p with h | h
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring

set_option maxHeartbeats 1000000 in
/-- **The squared error of all partitions at all prices.** -/
theorem noise_fact {w : ℕ → ℝ} (h : Reg f g c F K) (hw : Dense w) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ η ∧ ∀ᵐ X ∂sampleLaw f n, ∀ l, Chain (w n) 0 1 l →
        ∀ p, F ≤ 2*p → dd w n^2*ShortBins.total (ShortBins.noise f X) l ≤
          ShortBins.total (charge f (cutoff w n) p) l/dd w n + η*(1 + l.length/dd w n) + Y X := by
  have hc := h.c_pos
  have hF := h.F_pos
  have hK := h.K_pos
  obtain ⟨C, hC, hall⟩ := simultaneous_noise hc hF
  set L := Fast.gap w
  set d := countScale L
  have hs : Fast.Scales w L d := hw.scales
  have ht := threshold_ratio hc F hs.gap_top (hs.mass_ratio hc)
  have hG : Tendsto (fun n => longPrice c F (14*Real.log (L n))/L n) atTop (𝓝 0) := by
    have hu := (log_ratio hs.gap_top).const_mul (64*(4*F/c+2)*14)
    rw [mul_zero] at hu
    exact hu.congr fun n => by unfold longPrice; ring
  have a1 : Tendsto (fun n => 2*F*(threshold c F (L n) (mass c w n)/L n - 1)) atTop (𝓝 0) := by
    simpa using (ht.sub_const 1).const_mul (2*F)
  have a2 : Tendsto (fun n => F*(longPrice c F (14*Real.log (L n))/L n)) atTop (𝓝 0) := by
    simpa using hG.const_mul F
  have a3 : Tendsto (fun n => (2*F+2*K)*(threshold c F (L n) (mass c w n)/L n)/d n) atTop (𝓝 0) :=
    (ht.const_mul (2*F+2*K)).div_atTop hs.count_top
  have a4 : Tendsto (fun n => 4*F*C/L n^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hs.gap_top)
  filter_upwards [hs.ready hc hF, eventually_ge_atTop 2, a1.eventually (gt_mem_nhds (half_pos hη)),
    a2.eventually (gt_mem_nhds (half_pos hη)), a3.eventually (gt_mem_nhds hη),
    a4.eventually (gt_mem_nhds hη)] with n hn hn2 b1 b2 b3 b4
  obtain ⟨hr, hx⟩ := hn
  have hτ : 0 ≤ tiltSize (L n) (mass c w n) := by unfold tiltSize; positivity
  obtain ⟨R, r0, ri, re, _, hu⟩ := hall h.dens hn2 h.slopes hr.width hr.unit hr.grid hr.large hr.overhead
    hr.count hτ hr.tilt hr.support hr.cover hr.window hr.singles hr.pairs hr.mass_min
    hr.admissible hr.rounding hr.log_min hx
  have hL : 0 < L n := by linarith [hr.large]
  have hd := hr.count
  refine ⟨fun X => 4*F/(L n*d n)*R X, fun X => mul_nonneg (by positivity) (r0 X), ri.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left re (by positivity)) (le_trans (le_of_eq ?_) b4.le)
    field_simp
  filter_upwards [hu] with X hX l hl p hp
  obtain ⟨D, hD, hsum⟩ := Chain.bins hl hr.width
  have hin : ∀ e ∈ D, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 := fun e he => hD.1.proper e he
  have hav : ∀ e ∈ D, 0 ≤ avg f e ∧ avg f e ≤ F := fun e he => by
    obtain ⟨i1, i2, i3⟩ := hin e he
    exact ⟨hc.le.trans (h.avg_mem i1 i2 i3).1, (h.avg_mem i1 i2 i3).2⟩
  have hadj : ∀ l t r, (l,t) ∈ D → (t,r) ∈ D → |avg f (l,t) - avg f (t,r)| ≤ K*(r-l) := by
    intro a t r h1 h2
    obtain ⟨i1, i2, i3⟩ := hin _ h1
    obtain ⟨j1, j2, j3⟩ := hin _ h2
    simp only at i1 i2 i3 j1 j2 j3
    obtain ⟨y, hy, e1⟩ := avg_exists h.dens.cont i2
    obtain ⟨z, hz, e2⟩ := avg_exists h.dens.cont j2
    rw [e1, e2]
    refine (h.lip ⟨i1.trans hy.1, hy.2.trans i3⟩ ⟨j1.trans hz.1, hz.2.trans j3⟩).trans ?_
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hK.le <;> linarith [hy.1, hy.2, hz.1, hz.2]
  obtain ⟨z1, z2, z3, z4, z5⟩ := halves p hp hav hadj
  set za := fun e => min (avg f e) (2*p - avg f e)
  set zb := fun e => 2*max (avg f e - p) 0
  set u := splitAt (d n) (L n)
  set T := threshold c F (L n) (mass c w n)
  set G := longPrice c F (14*Real.log (L n))
  have n1 := hX D hD za (2*F) (2*K) (by positivity) (by positivity) z1 z3
  have n2 := hX D hD zb (2*F) (2*K) (by positivity) (by positivity) z2 z4
  change Extreme.noise (densLaw f) X D za ≤ T*min (Extreme.total (shorts D u) za) (Extreme.total D za/2) +
    T/2*(2*F+2*K) + G*Extreme.total (longs D u) za + 2*F*R X at n1
  change Extreme.noise (densLaw f) X D zb ≤ T*min (Extreme.total (shorts D u) zb) (Extreme.total D zb/2) +
    T/2*(2*F+2*K) + G*Extreme.total (longs D u) zb + 2*F*R X at n2
  have hT : L n ≤ T := hr.floor
  have hT0 : 0 ≤ T := hL.le.trans hT
  have hG0 : 0 ≤ G := by have := hr.log_min; unfold G longPrice; positivity
  have hcard : (D.card:ℝ) = l.length := by
    have := hsum fun _ => 1
    rw [total_one] at this; simpa using this
  have hN : (n:ℝ)*ShortBins.total (ShortBins.noise f X) l =
      Extreme.noise (densLaw f) X D za + Extreme.noise (densLaw f) X D zb := by
    rw [← hsum, Finset.mul_sum, Extreme.noise, Extreme.noise, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨i1, i2, i3⟩ := hin e he
    rw [← add_mul, z5, h.score_noise (by omega) i1 i2 i3]
  have hlong : Extreme.total (longs D u) za + Extreme.total (longs D u) zb ≤ F*D.card := by
    rw [Extreme.total, Extreme.total, ← Finset.sum_add_distrib, mul_comm, ← nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ F fun e he => ?_).trans ?_
    · rw [z5]; exact (hav e (Finset.mem_filter.mp he).1).2
    · exact nsmul_le_nsmul_left hF.le (Finset.card_le_card (Finset.filter_subset _ _))
  set B := Extreme.total (shorts D u) za + Extreme.total D zb/2 with hB
  have hB1 : B ≤ ShortBins.total (charge f u p) l := by
    rw [hB, ← hsum, Extreme.total, Extreme.total, shorts, Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    simp only [charge]
    split_ifs with hu
    · simp only [za, zb]
      rcases le_total (avg f e) p with h' | h'
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    · simp only [zb]; linarith
  have hB2 : B ≤ F*D.card := by
    rw [hB, Extreme.total, Extreme.total, shorts, Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib,
      mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ F fun e he => ?_
    have c1 := z5 e
    have c2 := (z1 e he).1
    have c3 := (z2 e he).1
    have c4 := (hav e he).2
    split_ifs <;> linarith
  have k1 := mul_le_mul_of_nonneg_left (min_le_left (Extreme.total (shorts D u) za) (Extreme.total D za/2)) hT0
  have k2 := mul_le_mul_of_nonneg_left (min_le_right (Extreme.total (shorts D u) zb) (Extreme.total D zb/2)) hT0
  have k3 := mul_le_mul_of_nonneg_left hlong hG0
  have hsumm : (n:ℝ)*ShortBins.total (ShortBins.noise f X) l ≤
      T*B + T*(2*F+2*K) + G*(F*D.card) + 4*F*R X := by
    rw [hN, hB]; linarith
  have hnd : (n:ℝ) = L n*d n^3 := dd_cube hL
  have e1 : d n^2*ShortBins.total (ShortBins.noise f X) l =
      (n:ℝ)*ShortBins.total (ShortBins.noise f X) l/(L n*d n) := by
    rw [hnd]; field_simp
  change d n^2*_ ≤ ShortBins.total (charge f u p) l/d n + η*(1+l.length/d n) + 4*F/(L n*d n)*R X
  rw [e1, div_le_iff₀ (by positivity)]
  refine hsumm.trans ?_
  have m0 : 0 ≤ (D.card:ℝ) := by positivity
  have hT1 : 0 ≤ T/L n - 1 := by rw [sub_nonneg, one_le_div hL]; exact hT
  have q1 : T = L n*(T/L n) := by field_simp
  have q2 : G = L n*(G/L n) := by field_simp
  have m1 : T*B ≤ L n*ShortBins.total (charge f u p) l + L n*(F*(T/L n - 1)*D.card) := by
    have : T*B = L n*B + L n*((T/L n - 1)*B) := by field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hB2 hT1
    have r1 := mul_le_mul_of_nonneg_left hB1 hL.le
    have r2 := mul_le_mul_of_nonneg_left this hL.le
    linarith
  have m2 : F*(T/L n - 1)*D.card ≤ η/4*D.card := mul_le_mul_of_nonneg_right (by linarith) m0
  have m3 : G*(F*D.card) ≤ L n*(η/2*D.card) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2.le m0) hL.le
    calc G*(F*D.card) = L n*(F*(G/L n)*D.card) := by field_simp
      _ ≤ _ := this
  have m4 : T*(2*F+2*K) ≤ L n*(η*d n) := by
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp b3.le) hL.le
    calc T*(2*F+2*K) = L n*((2*F+2*K)*(T/L n)) := by field_simp
      _ ≤ _ := this
  have m5 := mul_le_mul_of_nonneg_left m2 hL.le
  have m6 : 0 ≤ L n*(η*D.card) := by positivity
  rw [← hcard]
  have e2 : (ShortBins.total (charge f u p) l/d n + η*(1+D.card/d n) + 4*F/(L n*d n)*R X)*(L n*d n) =
      L n*ShortBins.total (charge f u p) l + L n*(η*d n) + L n*(η*D.card) + 4*F*R X := by field_simp; ring
  rw [e2]
  linarith

end OracleCount.ScanCount
