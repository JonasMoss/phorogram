module

public import FixedBin.Events
import Mathlib.Tactic

/-! Deterministic comparison on a Brownian window, for “Two rates in Lean” in
oracle/note/fixed-bin/README.md. We use a linear bound with arbitrarily small
intercept on both sides, and one trial on the right. No path argmax is needed. -/

open Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

theorem order_ge (s : ℝ) : 2 ≤ order s := by unfold order; split <;> decide

def distance (r s t : ℝ) := |F t - F s| / r

/-- Uniform error budget in units of the score multiplied by √n. -/
def Approx (n : ℕ) (a s y : ℝ) (W : ℝ≥0 → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t ∈ cuts, |g t - y + √(n:ℝ) * (65/64 - M t) -
    slope t * (W (F t).toNNReal - W (F s).toNNReal)| ≤
      √(radius n s) * (a + a * distance (radius n s) s t)

variable {n : ℕ} {a L s t y : ℝ} {W : ℝ≥0 → ℝ} {g : ℝ → ℝ}

private theorem rescale (hn : 1 ≤ n) (s t : ℝ) :
    √(n:ℝ) * |F t-F s| ^ order s =
    √(radius n s) * distance (radius n s) s t ^ order s := by
  have hr : 0 < radius n s := scale_pos hn _
  unfold distance
  rw [div_pow, show √(radius n s) = √(n:ℝ) * (radius n s) ^ order s from
    (balance hn (order_ge _)).symm]
  field_simp

/-- A single trial suffices to rule out fits too close to either population cut. -/
theorem profitable (hn : 1 ≤ n) (hs : s = first ∨ s = second) (ha : 0 < a)
    (hr : radius n s ≤ 1/10) (hw : Window a L (radius n s) (F s).toNNReal W)
    (he : Approx n a s y W g) :
    ∃ t ∈ cuts, y + 20*a*√(radius n s) ≤ g t := by
  have hp : 0 < radius n s := scale_pos hn _
  obtain ⟨u, hu, hd⟩ := hw.dip
  have hu' : 0 ≤ (u:ℝ) := u.coe_nonneg
  obtain ⟨t,ht,hft⟩ := trial hs (u := radius n s * u)
    ⟨by positivity,(mul_le_of_le_one_right hp.le hu).trans hr⟩
  have huq : distance (radius n s) s t = u := by
    unfold distance
    rw [hft, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    field_simp
  have huq' : (F t).toNNReal = (F s).toNNReal + (radius n s).toNNReal*u := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, coe_toNNReal _ (F_mem ht).1,
      coe_toNNReal _ (F_mem (center_mem hs)).1, coe_toNNReal _ hp.le, hft]
  rw [← huq'] at hd
  have hl := (abs_le.mp (he t ht)).1
  rw [huq] at hl
  have hgap : √(n:ℝ) * (65/64 - M t) ≤ 100 * √(radius n s) * u := by
    have hpow : (u:ℝ) ^ order s ≤ u := by
      simpa using pow_le_pow_of_le_one hu' hu (show 1 ≤ order s by linarith [order_ge s])
    calc
      _ ≤ √(n:ℝ) * (100 * |F t - F s| ^ order s) :=
          mul_le_mul_of_nonneg_left (upper_gap hs ht) (sqrt_nonneg _)
      _ = 100 * √(radius n s) * (u:ℝ) ^ order s := by
          rw [mul_left_comm, rescale hn, huq, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpos : 0 ≤ W (F s).toNNReal - W (F t).toNNReal :=
    (show 0 ≤ √(radius n s) * (100*a + 500*(u:ℝ)) by positivity).trans hd.le
  have hsign := mul_le_mul_of_nonneg_right (slope_bounds ht).2 hpos
  have ha' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha.le hu) (sqrt_nonneg (radius n s))
  refine ⟨t,ht,?_⟩
  linarith only [hl, hd, hsign, hgap, ha',
    mul_nonneg (sqrt_nonneg (radius n s)) hu', mul_nonneg (sqrt_nonneg (radius n s)) ha.le]

def capSlope (a L : ℝ) := 2*L+a
def inner (a L : ℝ) := a / capSlope a L
def outer (a L : ℝ) := 1 + 10000000000 * capSlope a L
def gainCap (a L : ℝ) := 3*a + capSlope a L * outer a L

/-- Upper bound for all cuts on the side of the selected center. -/
theorem window_upper (hn : 1 ≤ n) (ht : t ∈ cuts) (hs : s = near t)
    (hw : Window a L (radius n s) (F s).toNNReal W) (he : Approx n a s y W g) :
    let u := distance (radius n s) s t
    g t - y ≤ √(radius n s) * (3*a + capSlope a L * u - 1/10000000000 * u ^ order s) := by
  have hc : s = first ∨ s = second := hs.symm ▸ near_cases t
  have hf := (F_mem (center_mem hc)).1
  have hcap := hw.cap (F t).toNNReal
  rw [coe_toNNReal _ (F_mem ht).1, coe_toNNReal _ hf] at hcap
  have hab : |slope t| ≤ 2 := abs_le.mpr ⟨(slope_bounds ht).1, by linarith [(slope_bounds ht).2]⟩
  have hterm := (le_abs_self (slope t * (W (F t).toNNReal - W (F s).toNNReal))).trans
    ((abs_mul _ _).le.trans (mul_le_mul hab hcap (abs_nonneg _) (by norm_num)))
  have hg : 1/10000000000 * |F t - F s| ^ order s ≤ 65/64 - M t := hs.symm ▸ lower_gap ht
  have hd := mul_le_mul_of_nonneg_left hg (sqrt_nonneg (n:ℝ))
  rw [mul_left_comm, rescale hn] at hd
  have hu := (abs_le.mp (he t ht)).2
  dsimp only [capSlope,distance] at *
  linarith only [hterm,hd,hu]

theorem localized (hn : 1 ≤ n) (ht : t ∈ cuts) (hs : s = near t)
    (ha : 0 < a) (hL : 0 < L)
    (hw : Window a L (radius n s) (F s).toNNReal W) (he : Approx n a s y W g)
    (h : y + 19*a*√(radius n s) ≤ g t) :
    let u := distance (radius n s) s t
    inner a L ≤ u ∧ u ≤ outer a L ∧ g t ≤ y + √(radius n s) * gainCap a L := by
  let u := distance (radius n s) s t
  have hu : 0 ≤ u := div_nonneg (abs_nonneg _) (scale_pos hn _).le
  have hr : 0 < √(radius n s) := sqrt_pos.mpr (scale_pos hn _)
  have hB : 0 < capSlope a L := by unfold capSlope; positivity
  have hb := window_upper hn ht hs hw he
  have h1 : 19*a ≤ 3*a + capSlope a L*u - 1/10000000000*u^order s := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hb,h]
  have hl : inner a L ≤ u := by
    apply (div_le_iff₀ hB).mpr
    linarith only [h1,ha,pow_nonneg hu (order s)]
  have hh : u ≤ outer a L := by
    by_contra! bad
    unfold outer at bad
    have hu' : 1 ≤ u := by linarith
    have hpow := pow_le_pow_right₀ hu' (order_ge s)
    have big := mul_le_mul_of_nonneg_left bad.le hu
    linarith only [big, hpow, h1, ha, hu]
  refine ⟨hl,hh,?_⟩
  have aux : 3*a + capSlope a L*u - 1/10000000000*u^order s ≤ gainCap a L := by
    unfold gainCap
    linarith only [mul_le_mul_of_nonneg_left hh hB.le, pow_nonneg hu (order s)]
  linarith only [hb, mul_le_mul_of_nonneg_left aux hr.le]

end OracleCount.FixedBin
