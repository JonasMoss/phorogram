module

public import StringLines.Steep
public import StringSlope.Point
import Mathlib.Tactic

/-! # Straight lines through averages of the taut string

`avg i` is the mean of the string over the k bins from the knot i, and `mid i` the midpoint of
these bins. `lines` joins the points (mid i, avg i) by straight lines, without the first two and the
last two bins of the string, and is constant beyond the first and the last point. `lines_err` bounds
its distance to a steep density when the sample is good. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {n m a b i j k : ℕ} {X : Fin n → ℝ} {f d S : ℝ → ℝ} {t w : ℕ → ℝ}
  {ε σ c L H A M D E Λ κ η r x y z v p q s : ℝ}

/-- The mean of the string over the bins i, …, i+k-1. -/
def avg (t w : ℕ → ℝ) (k i : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico i (i+k), w j * (t (j+1) - t j)) / (t (i+k) - t i)

/-- The midpoint of these bins. -/
def mid (t : ℕ → ℝ) (k i : ℕ) : ℝ := (t i + t (i+k))/2

/-- The straight lines through the points (mid i, avg i) with 2 ≤ i ≤ m-2-k, for a string with m
bins. It is constant before the first and after the last point, and 0 if there is no point. -/
def lines (m k : ℕ) (t w : ℕ → ℝ) (x : ℝ) : ℝ :=
  if m < k+4 then 0 else if x < mid t k 2 then avg t w k 2 else
    if mid t k (m-2-k) ≤ x then avg t w k (m-2-k) else
      ∑ i ∈ Finset.Ico 2 (m-2-k), if x ∈ Ico (mid t k i) (mid t k (i+1)) then
        avg t w k i + (x - mid t k i)/(mid t k (i+1) - mid t k i) * (avg t w k (i+1) - avg t w k i)
      else 0

section
set_option linter.unusedSectionVars false
variable (T : Taut (upCdf X) (loCdf X) S ε m t w)
include T

theorem avg_eq (hi : i + k ≤ m) : avg t w k i = (S (t (i+k)) - S (t i))/(t (i+k) - t i) := by
  unfold avg
  congr 1
  rw [Finset.sum_congr rfl fun j hj => (step T (i := j)
    (by have := (Finset.mem_Ico.mp hj).2; omega)).symm]
  exact Finset.sum_Ico_sub (fun j => S (t j)) (Nat.le_add_right i k)

theorem mid_lt (hi : i+k+1 ≤ m) : mid t k i < mid t k (i+1) := by
  unfold mid
  have h1 := T.lt i (by omega)
  have h2 := T.lt (i+k) (by omega)
  rw [show i+1+k = i+k+1 by omega]; linarith

theorem mid_mem (_ : i+k ≤ m) : mid t k i ∈ Icc (t i) (t (i+k)) := by
  have := T.mono (Nat.le_add_right i k)
  unfold mid; constructor <;> linarith

/-- The value of the lines between two points. -/
theorem lines_between (h1 : 2 ≤ i) (h2 : i < m-2-k) (hx : x ∈ Ico (mid t k i) (mid t k (i+1))) :
    lines m k t w x = avg t w k i +
      (x - mid t k i)/(mid t k (i+1) - mid t k i) * (avg t w k (i+1) - avg t w k i) := by
  classical
  have hmono : ∀ a b, a ≤ b → b+k ≤ m → mid t k a ≤ mid t k b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; rfl
    | succ b _ ih => intro hb; exact (ih (by omega)).trans (mid_lt T (by omega)).le
  unfold lines
  rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr ((hmono 2 i h1 (by omega)).trans hx.1)),
    ite_eq_right (not_le.mpr (hx.2.trans_le (hmono (i+1) (m-2-k) h2 (by omega)))),
    Finset.sum_eq_single i]
  · exact ite_eq_left hx
  · intro j hj hne
    have hj' := Finset.mem_Ico.mp hj
    refine ite_eq_right fun h => ?_
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact absurd (h.2.trans_le (hmono (j+1) i h3 (by omega))) (not_lt.mpr hx.1)
    · exact absurd (hx.2.trans_le (hmono (i+1) j h3 (by omega))) (not_lt.mpr h.1)
  · exact fun h => absurd (Finset.mem_Ico.mpr ⟨h1, h2⟩) h

theorem exists_between (hm : k+4 ≤ m) (h1 : mid t k 2 ≤ x) (h2 : x < mid t k (m-2-k)) :
    ∃ i, 2 ≤ i ∧ i < m-2-k ∧ x ∈ Ico (mid t k i) (mid t k (i+1)) := by
  classical
  have hex : ∃ i, x < mid t k (i+1) ∧ 2 ≤ i+1 := ⟨m-3-k, by rwa [show m-3-k+1 = m-2-k by omega], by omega⟩
  have hs := Nat.find_spec hex
  set i := Nat.find hex with hi
  have h3 : 2 ≤ i := by
    by_contra h
    have : i+1 = 2 := by omega
    rw [this] at hs; linarith [hs.1]
  have h4 : i ≤ m-3-k := Nat.find_min' hex ⟨by rwa [show m-3-k+1 = m-2-k by omega], by omega⟩
  have h5 := Nat.find_min hex (m := i-1) (by omega)
  rw [show i-1+1 = i by omega] at h5
  exact ⟨i, h3, by omega, not_lt.mp fun h => h5 ⟨h, h3⟩, hs.1⟩

/-- The length of a run of bins. -/
theorem run_length (hD : ∀ l, i ≤ l → l < i+j → t (l+1) - t l ≤ D) : t (i+j) - t i ≤ j * D := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih fun l h1 h2 => hD l h1 (by omega)
    have h2 := hD (i+j) (by omega) (by omega)
    push_cast; rw [← add_assoc]; linarith

/-! ### The error of an average -/

variable (h : Steep f d σ c L H) (hf : H1Density f) (H' : Stretch m w 0 (m-1))
include h hf

theorem L_nonneg : 0 ≤ L := (abs_nonneg _).trans (h.up 0 ⟨le_rfl, zero_le_one⟩)

theorem slope_int (hu : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : ∫ y in p..q, |deriv f y| ≤ L * (q-p) := by
  have h1 : ∫ y in p..q, |deriv f y| ≤ ∫ _ in p..q, L :=
    intervalIntegral.integral_mono_on_of_le_Ioo hpq (deriv_int hf hu hpq hq).abs
      intervalIntegrable_const fun y hy => by
        have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hu.trans_lt hy.1, hy.2.trans_le hq⟩
        rw [((h.der y ⟨hy'.1.le, hy'.2.le⟩).hasDerivAt (Icc_mem_nhds hy'.1 hy'.2)).deriv]
        exact h.up y ⟨hy'.1.le, hy'.2.le⟩
  refine h1.trans_eq ?_
  simp; ring

theorem bend_int (hu : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (hx : x ∈ Icc p q) :
    ∫ y in p..q, |deriv f y - d x| ≤ H * (q-p)^2 := by
  have h1 : ∫ y in p..q, |deriv f y - d x| ≤ ∫ _ in p..q, H*(q-p) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hpq
      ((deriv_int hf hu hpq hq).sub intervalIntegrable_const).abs
      intervalIntegrable_const fun y hy => by
        have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hu.trans_lt hy.1, hy.2.trans_le hq⟩
        rw [((h.der y ⟨hy'.1.le, hy'.2.le⟩).hasDerivAt (Icc_mem_nhds hy'.1 hy'.2)).deriv]
        refine (h.lip y ⟨hy'.1.le, hy'.2.le⟩ x ⟨hu.trans hx.1, hx.2.trans hq⟩).trans
          (mul_le_mul_of_nonneg_left ?_ h.H0)
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  refine h1.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

include H'

/-- **The error of an average of k bins.** -/
theorem avg_err (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M) (hn : 3 ≤ n) (hnM : 2*M ≤ n)
    (hinj : Function.Injective X) (hX : GridErr f n X) (hR : NoRun f k n X)
    (hK : 81*M*Real.log n < k) (h1 : 2 ≤ i) (h2 : i+k+2 ≤ m) (hη : 0 ≤ η)
    (hκ : 2048*M^2*L^2*(Real.log n^3/((n:ℝ)^2*k)) ≤ η^6) :
    |avg t w k i - (∫ x in t i..t (i+k), f x)/(t (i+k) - t i)| ≤ 40*M*η := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have hK0 : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hK
  have hk : 0 < k := by exact_mod_cast hK0
  have hu := (knot_mem T (i := i) (by omega)).1
  have hv := (knot_mem T (i := i+k) (by omega)).2
  have huv : t i < t (i+k) := T.strict (by omega) (by omega)
  have hw : 0 < t (i+k) - t i := sub_pos.mpr huv
  have hcnt := stretch_cnt T H' (u := t i) (v := t (i+k)) (c := i) (K := k) (by omega) (by omega)
    le_rfl le_rfl
  have h3 := noise_run hf hM hM1 hn hnM hX hR hK (dir_or w 0) hu huv hv
    (fun u' v' q1 q2 => stretch_run T H' hinj (c := i) (K := k) (by omega) (by omega) q1 q2) hcnt
    (A := L) fun u' v' q1 q2 q3 q4 => slope_int T h hf q1 (q2.trans (huv.le.trans q3)) q4
  set P := ∫ x in t i..t (i+k), f x
  set ℓ := t (i+k) - t i
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg huv.le fun x hx =>
    hf.nonneg x ⟨hu.trans hx.1, hx.2.trans hv⟩
  have hPM : P ≤ M*ℓ := mass_le hf hM hu huv.le hv
  set lam := Real.log n / n
  have hlam : 0 < lam := by positivity
  have h4 : lam ≤ P := by
    by_contra! hlt
    have g1 : cnt X (t i) (t (i+k)) / n ≤ P + 40*M*errBound n P := by
      rw [cnt_eq (by omega) huv.le]
      have := (abs_le.mp (closed_le_gapErr.trans (hX.gapErr hf hM hM1 hn hu huv.le hv))).2
      rw [prim_diff hf hu huv.le hv] at this; linarith
    have g2 : errBound n P ≤ 2*lam := by
      have : √(P*lam) ≤ lam := by
        rw [Real.sqrt_le_left hlam.le]; nlinarith
      change √(P*lam) + lam ≤ _; linarith
    have g3 : (k:ℝ)/n ≤ 81*M*lam := by
      calc (k:ℝ)/n ≤ cnt X (t i) (t (i+k)) / n := by gcongr
        _ ≤ P + 40*M*errBound n P := g1
        _ ≤ lam + 40*M*(2*lam) := by gcongr
        _ ≤ 81*M*lam := by nlinarith
    rw [div_le_iff₀ hn0] at g3
    have : 81*M*lam*n = 81*M*Real.log n := by simp only [lam]; field_simp
    linarith
  have hE0 : 0 ≤ errBound n P := errBound_nonneg _ _
  have h5 : errBound n P^2 ≤ 4*(M*ℓ*lam) := by
    have g1 : errBound n P ≤ 2*√(P*lam) := by
      have : lam ≤ √(P*lam) := Real.le_sqrt_of_sq_le (by nlinarith)
      change √(P*lam) + lam ≤ _; linarith
    have := pow_le_pow_left₀ hE0 g1 2
    rw [mul_pow, Real.sq_sqrt (by positivity), show (2:ℝ)^2 = 4 by norm_num] at this
    refine this.trans ?_
    gcongr
  have h6 : (errBound n P/ℓ)^6 ≤ η^6 := by
    refine le_trans ?_ hκ
    calc (errBound n P/ℓ)^6 = (errBound n P/ℓ^2)^2 * (errBound n P^2/ℓ)^2 := by field_simp
      _ ≤ (128*(Real.log n/k)*L^2) * (4*(M*ℓ*lam)/ℓ)^2 := by gcongr
      _ = _ := by simp only [lam]; field_simp; ring
  have h7 : errBound n P/ℓ ≤ η := le_of_pow_le_pow_left₀ (by norm_num) hη h6
  -- the string at the two ends
  have t1 := touch T H' (i := i) (by omega) (by omega)
  have t2 := touch T H' (i := i+k) (by omega) (by omega)
  obtain ⟨e, he⟩ := wall_gam f X (dir w 0)
  rw [avg_eq T (by omega), t1, t2, he, he, ← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have h8 := (gam_le_gapErr (f := f) (X := X) (y := t i) (z := t (i+k)) e e).trans
    (hX.gapErr hf hM hM1 hn hu huv.le hv)
  have h9 := prim_diff hf hu huv.le hv
  rw [div_le_iff₀ hw] at h7
  have e1 : prim f (t (i+k)) + gam f X e (t (i+k)) + dir w 0*ε -
      (prim f (t i) + gam f X e (t i) + dir w 0*ε) - P =
      gam f X e (t (i+k)) - gam f X e (t i) := by linarith
  rw [e1]
  calc _ ≤ 40*M*errBound n P := h8
    _ ≤ 40*M*(η*ℓ) := by gcongr
    _ = _ := by ring

omit H'
/-! ### The error of the lines -/

/-- **The distance to the density.** κ is the error of an average, Λ bounds the length of k+1 inner
bins, and E the length of the first or last k+2 bins. -/
theorem lines_err (hm : k+4 ≤ m) (hk : 0 < k)
    (hκ : ∀ i, 2 ≤ i → i+k+2 ≤ m →
      |avg t w k i - (∫ x in t i..t (i+k), f x)/(t (i+k) - t i)| ≤ κ)
    (hΛ : ∀ i, 1 ≤ i → i+k+2 ≤ m → t (i+k+1) - t i ≤ Λ)
    (hE1 : t (2+k) ≤ E) (hE2 : 1 - t (m-2-k) ≤ E) (hx : x ∈ Icc (0:ℝ) 1) :
    |lines m k t w x - f x| ≤ κ + H*Λ^2 ∨
      ((x ≤ E ∨ 1-E ≤ x) ∧ |lines m k t w x - f x| ≤ κ + L*E) := by
  classical
  have hL := L_nonneg T h hf
  have far {i : ℕ} (h1 : 2 ≤ i) (h2 : i+k+2 ≤ m) {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ t i)
      (hq' : t (i+k) ≤ q) (hq : q ≤ 1) (hxx : x ∈ Icc p q) (hE : q - p ≤ E) :
      |avg t w k i - f x| ≤ κ + L*E := by
    have g1 := mean_move hf hp hq hp' (T.strict (show i < i+k by omega) (by omega)) hq' hxx 0
    simp only [zero_mul, sub_zero] at g1
    have g2 := slope_int T h hf hp (hxx.1.trans hxx.2) hq
    have g3 : L*(q-p) ≤ L*E := by gcongr
    calc |avg t w k i - f x| ≤ _ + _ := abs_sub_le _ ((∫ x in t i..t (i+k), f x)/(t (i+k) - t i)) _
      _ ≤ _ := by linarith [hκ i h1 h2]
  rcases lt_or_ge x (mid t k 2) with h1 | h1
  · right
    have g1 := (mid_mem T (i := 2) (k := k) (by omega)).2
    have e : lines m k t w x = avg t w k 2 := by
      unfold lines; rw [ite_eq_right (by omega), ite_eq_left h1]
    refine ⟨.inl (by linarith), ?_⟩
    rw [e]
    exact far le_rfl (by omega) le_rfl (knot_mem T (by omega)).1 le_rfl (knot_mem T (by omega)).2
      ⟨hx.1, h1.le.trans g1⟩ (by linarith)
  rcases le_or_gt (mid t k (m-2-k)) x with h2 | h2
  · right
    have g1 := (mid_mem T (i := m-2-k) (k := k) (by omega)).1
    have e : lines m k t w x = avg t w k (m-2-k) := by
      unfold lines; rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr h1), ite_eq_left h2]
    refine ⟨.inr (by linarith), ?_⟩
    rw [e]
    exact far (by omega) (by omega) (knot_mem T (by omega)).1 le_rfl (knot_mem T (by omega)).2 le_rfl
      ⟨g1.trans h2, hx.2⟩ hE2
  left
  obtain ⟨i, i1, i2, hi⟩ := exists_between T hm h1 h2
  rw [lines_between T i1 i2 hi]
  have m1 := (mid_mem T (i := i) (k := k) (by omega)).1
  have m2 := (mid_mem T (i := i+1) (k := k) (by omega)).2
  have hxx : x ∈ Icc (t i) (t (i+k+1)) := by
    rw [show i+1+k = i+k+1 by omega] at m2
    exact ⟨m1.trans hi.1, hi.2.le.trans m2⟩
  have hp := (knot_mem T (i := i) (by omega)).1
  have hq := (knot_mem T (i := i+k+1) (by omega)).2
  have hΛ' := hΛ i (by omega) (by omega)
  have g2 := bend_int T h hf hp (hxx.1.trans hxx.2) hq hxx
  have g3 : H*(t (i+k+1) - t i)^2 ≤ H*Λ^2 := by
    have := h.H0
    have : 0 ≤ t (i+k+1) - t i := by linarith [hxx.1, hxx.2]
    gcongr
  have near {l : ℕ} (l1 : i ≤ l) (l2 : l ≤ i+1) :
      |avg t w k l - (f x + d x*(mid t k l - x))| ≤ κ + H*Λ^2 := by
    have g1 := mean_move hf hp hq (T.mono l1) (T.strict (show l < l+k by omega) (by omega))
      (T.mono (by omega : l+k ≤ i+k+1)) hxx (d x)
    calc |avg t w k l - (f x + d x*(mid t k l - x))| =
        |(avg t w k l - (∫ x in t l..t (l+k), f x)/(t (l+k) - t l)) +
          ((∫ x in t l..t (l+k), f x)/(t (l+k) - t l) - d x*((t l + t (l+k))/2) - (f x - d x*x))| := by
          unfold mid; congr 1; ring
      _ ≤ _ + _ := abs_add_le _ _
      _ ≤ _ := by linarith [hκ l (by omega) (by omega)]
  have n2 := near (Nat.le_succ i) le_rfl
  rw [Nat.succ_eq_add_one] at n2
  replace n2 := abs_le.mp n2
  have n1 := abs_le.mp (near le_rfl (Nat.le_succ i))
  have hgap : 0 < mid t k (i+1) - mid t k i := sub_pos.mpr (mid_lt T (by omega))
  obtain ⟨q, hq'⟩ : ∃ q, q = (x - mid t k i)/(mid t k (i+1) - mid t k i) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq']; exact div_nonneg (sub_nonneg.mpr hi.1) hgap.le
  have q1 : q ≤ 1 := by rw [hq', div_le_one hgap]; linarith [hi.2]
  have q2 : q*(mid t k (i+1) - mid t k i) = x - mid t k i := by
    rw [hq', div_mul_cancel₀ _ hgap.ne']
  rw [← hq']
  have e : avg t w k i + q*(avg t w k (i+1) - avg t w k i) - f x =
      (1-q)*(avg t w k i - (f x + d x*(mid t k i - x))) +
        q*(avg t w k (i+1) - (f x + d x*(mid t k (i+1) - x))) := by
    linear_combination (d x)*q2
  rw [e, abs_le]
  constructor <;> nlinarith [mul_nonneg q0 (sub_nonneg.mpr n1.1), mul_nonneg q0 (sub_nonneg.mpr n1.2)]

end

end OracleCount.StringLines
