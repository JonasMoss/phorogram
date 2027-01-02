module
public import RegularSecond.LineSpline.Exception

/-! # A smaller exceptional set at the gap scale

We only need a power saving over the gap scale. Applying the folded
Bessel bound with auxiliary resolution n^(1/12 + 1/1000) and threshold
n^(-1/6 - 1/2000) keeps the cardinality below m₀^0.51. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {f f' v p : ℝ → ℝ} {C c η h δ : ℝ} {n m : ℕ} {k : ℝ → ℝ → ℝ}
open Spline (Ord ord_small five_sixths)

open Classical in
/-- The exceptional grids. -/
def exceptional (v : ℝ → ℝ) (C c : ℝ) (n : ℕ) : Finset ℕ :=
  (window (LineSpline.pr v) (1 / 100) n).filter fun m =>
    thr C c * (n:ℝ) ^ (-(1 / 6 + 1 / 2000) : ℝ) < |wave v (gap4 c n) m|

theorem mem_exceptional : m ∈ exceptional v C c n ↔ m ∈ window (LineSpline.pr v) (1 / 100) n ∧
    thr C c * (n:ℝ) ^ (-(1 / 6 + 1 / 2000) : ℝ) < |wave v (gap4 c n) m| := by
  classical
  simp [exceptional]

theorem exceptional_card (D : LineSpline.Dens U f v C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((exceptional v C c n).card : ℝ) ≤ bestCount (LineSpline.pr v) n ^ (51 / 100 : ℝ) := by
  have hA := D.energy_pos
  have hC := D.mod.pos
  set A := ∫ x, v x ^ 2 with hAd
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  set a := (slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  filter_upwards [nums D hc, window_near hA (by norm_num : (1 / 100 : ℝ) < 1 / 4),
    ord_small (2 * A * (2 * C * c)) (a := 1 / 12 + 1 / 1000 - 1 / 4 + 2 * (1 / 6 + 1 / 2000))
      (b := 17 / 100) (ε := a ^ (51 / 100 : ℝ)) (by norm_num) (by positivity)] with n O h1 h2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  set δ := gap4 c n
  have hδ : 0 < δ := O.pos
  set K := ⌈(n:ℝ) ^ (1 / 12 + 1 / 1000 : ℝ)⌉₊
  have hp1 : 1 ≤ (n:ℝ) ^ (1 / 12 + 1 / 1000 : ℝ) := one_le_rpow hn1 (by norm_num)
  have hK0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK1 : (n:ℝ) ^ (1 / 12 + 1 / 1000 : ℝ) ≤ K := Nat.le_ceil _
  have hK2 : (K:ℝ) ≤ 2 * (n:ℝ) ^ (1 / 12 + 1 / 1000 : ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ) ^ (1 / 12 + 1 / 1000 : ℝ))).le
    unfold K
    linarith only [hp1, this]
  set t := (n:ℝ) ^ (-(1 / 6 + 1 / 2000) : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have hthr : √(2 * C * (1 / K)) * √(2 * C * δ) + t ≤ thr C c * t := by
    have o1 : Ord n ((K:ℝ)⁻¹) 1 (-(1 / 12 + 1 / 1000)) := by
      simpa using Ord.inv hn one_pos (x := (K:ℝ)) (a := 1 / 12 + 1 / 1000) (by simpa using hK1)
    have k := Ord.const (N := (n:ℝ)) (show 0 ≤ 2 * C by positivity)
    have b3 := (((k.mul hn o1).sqrt hn).mul hn ((k.mul hn O.d).sqrt hn)).2
    rw [show (0 + -(1 / 12 + 1 / 1000)) / 2 + (0 + -(1 / 4)) / 2 = (-(1 / 6 + 1 / 2000) : ℝ) by norm_num,
      mul_one] at b3
    rw [thr, one_div]
    change √(2 * C * (K:ℝ)⁻¹) * √(2 * C * δ) ≤ _ * t at b3
    linarith
  have h3 := wave_few D.mod D.dom hδ O.le hK0 ht0 (exceptional v C c n) fun m hm => by
    obtain ⟨m1, m2⟩ := mem_exceptional.mp hm
    exact ⟨(O.menu m (O.close m (h1 m m1)).1).1, hthr.trans_lt m2⟩
  refine h3.trans ?_
  have o : Ord n (K * A * (2 * C * δ) / t ^ 2) (2 * A * (2 * C * c))
      (1 / 12 + 1 / 1000 - 1 / 4 + 2 * (1 / 6 + 1 / 2000)) := by
    refine ⟨by positivity, ?_⟩
    have b1 : 2 * C * δ ≤ 2 * C * c * (n:ℝ) ^ (-(1/4) : ℝ) := by
      rw [mul_assoc (2 * C)]; exact mul_le_mul_of_nonneg_left O.d.2 (by positivity)
    have e : (t ^ 2)⁻¹ = (n:ℝ) ^ (2 * (1 / 6 + 1 / 2000) : ℝ) := by
      rw [ht, ← rpow_natCast, ← rpow_mul hn.le, ← rpow_neg hn.le]; congr 1; push_cast; ring
    rw [div_eq_mul_inv _ (t ^ 2), e, rpow_add hn, sub_eq_add_neg, rpow_add hn]
    calc _ ≤ (2 * (n:ℝ) ^ (1 / 12 + 1 / 1000 : ℝ)) * A * (2 * C * c * (n:ℝ) ^ (-(1/4) : ℝ)) *
          (n:ℝ) ^ (2 * (1 / 6 + 1 / 2000) : ℝ) := by gcongr
      _ = _ := by ring
  refine (h2 _ o).trans_eq ?_
  rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num

/-- The error off the exceptional grids is below the gap. -/
private theorem below_gap_small (hA : 0 < slopeEnergy f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    2 * (n:ℝ) ^ (-(5 / 6 + 1 / 4000) : ℝ) ≤ ε * Gap.gapScale f' n := by
  set a := (slopeEnergy f' / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  have hsa : 0 < √a := sqrt_pos.mpr ha
  filter_upwards [eventually_log_le (1 / 2) (by norm_num : (0:ℝ) < 1 / 4000)
    (show 0 < ε * √a / 2 by positivity), eventually_log_ge 1, eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  rw [← sqrt_eq_rpow] at h1
  have hl : 0 < √(log n) := sqrt_pos.mpr (by linarith)
  have h5 := five_sixths hA h3
  have e : Gap.gapScale f' n = √a * (n:ℝ) ^ (-(5 / 6) : ℝ) / √(log n) := by
    rw [h5, Gap.gapScale, ← mul_assoc, mul_inv_cancel₀ hsa.ne', one_mul, div_div]
  rw [e, mul_div_assoc', le_div_iff₀ hl, neg_add, rpow_add hn]
  have hp : (n:ℝ) ^ (-(1 / 4000) : ℝ) * (n:ℝ) ^ (1 / 4000 : ℝ) = 1 := by rw [← rpow_add hn]; norm_num
  calc _ ≤ 2 * ((n:ℝ) ^ (-(5 / 6) : ℝ) * (n:ℝ) ^ (-(1 / 4000) : ℝ)) *
        (ε * √a / 2 * (n:ℝ) ^ (1 / 4000 : ℝ)) := by gcongr
    _ = ε * √a * (n:ℝ) ^ (-(5 / 6) : ℝ) * ((n:ℝ) ^ (-(1 / 4000) : ℝ) * (n:ℝ) ^ (1 / 4000 : ℝ)) := by ring
    _ = _ := by rw [hp]; ring

theorem off_exceptional (D : LineSpline.Dens U f v C) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ g d r, Fine U f v c 0 n g d r → ∀ m ∈ window (LineSpline.pr v) (1 / 100) n,
      m ∉ exceptional v C c n →
      |exc f v d c (fun x => g x - f x) r n m| ≤ η * Gap.gapScale (LineSpline.pr v) n := by
  let K₀ := thr C c
  have hA := D.energy_pos
  set a := (slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  obtain ⟨Kr, h1⟩ := rest_ord (c := c) D
  obtain ⟨Ks, h3⟩ := sg_ord (c := c) D
  set k := 2 * a⁻¹ with hk
  have hk0 : 0 < k := by positivity
  filter_upwards [nums D hc, window_near hA (by norm_num : (1 / 100 : ℝ) < 1 / 4),
    ord_small (2 * (Kr * k ^ 2) + 2 * (K₀ * k ^ 2) + Ks * (a ^ (19/25 : ℝ) * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)) +
      2 * 2) (a := -(5 / 6 + 1 / 2000)) (b := -(5 / 6 + 1 / 4000)) (ε := 1) (by norm_num) one_pos,
    below_gap_small hA hη]
    with n O h4 h5 h6 g d r F m hm hnexc
  have hw : |wave v (gap4 c n) m| ≤ K₀ * (n:ℝ) ^ (-(1 / 6 + 1 / 2000) : ℝ) :=
    not_lt.mp fun h => hnexc (mem_exceptional.mpr ⟨hm, h⟩)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hcl := h4 m hm
  obtain ⟨hmm, hmi⟩ := O.close m hcl
  obtain ⟨hm0, hmi1⟩ := O.menu m hmm
  have hd : Ord n |(m:ℝ) - bestCount (LineSpline.pr v) n| (a ^ (19/25 : ℝ)) (19 / 75) := by
    refine ⟨abs_nonneg _, (mem_window.mp hm).trans_eq ?_⟩
    rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num
  have b4 : Ord n (2 * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)) 2 (-(5 / 6 + 1 / 100)) := ⟨by positivity, le_rfl⟩
  have h8 := exc_ord D O F hmm (h1 O hmi1 F.nrm_ord)
    ⟨abs_nonneg _, hw⟩ (h3 O F.nrm_ord) hd hmi le_rfl (b4.mono hn1 (show -(5 / 6 + 1 / 100 : ℝ) ≤ -(5 / 6 + 1 / 2000) by norm_num)) (a := a⁻¹) rfl
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := F.rand m hmm
  rw [zero_mul, add_zero] at h9
  let S := (2 * (Kr * k ^ 2) + 2 * (K₀ * k ^ 2) + Ks * (a ^ (19/25 : ℝ) * (k * a⁻¹ ^ 2 + k ^ 2 * a⁻¹)) +
      2 * 2) * (n:ℝ) ^ (-(5 / 6 + 1 / 2000) : ℝ)
  have h10 : S ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 4000) : ℝ) := by
    rcases le_total 0 S with h | h
    · simpa using h5 S ⟨h, le_rfl⟩
    · exact h.trans (by positivity)
  unfold S at h10
  linarith only [h8, h9, h10, h6, abs_nonneg (exc f v d c (fun x => g x - f x) r n m)]

end OracleCount.RegularSecond.Parity
