module

public import StringLines.Steep
public import StringSlope.Point
import Mathlib.Tactic

/-! # Straight lines through averages of the taut string

`avg i` is the mean of the string over the k bins from the knot i, and `mid i` the midpoint of
these bins. Where the string turns the same way at all knots nearby and its bins are short
(`Quiet`), `lines` joins the points (mid i, avg i) by straight lines. Elsewhere it is the slope of
the string. `block_near`: there are quiet blocks where the density is steep. `avg_err`, `join_err`:
the error on every quiet block, for a good sample. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {n m a b i j k : ℕ} {X : Fin n → ℝ} {f S : ℝ → ℝ} {t w : ℕ → ℝ}
  {ε σ c H A M D κ η r x y z v p q s lam : ℝ} {Z : Finset ℝ}

/-- The mean of the string over the bins i, …, i+k-1. -/
def avg (t w : ℕ → ℝ) (k i : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico i (i+k), w j * (t (j+1) - t j)) / (t (i+k) - t i)

/-- The midpoint of these bins. -/
def mid (t : ℕ → ℝ) (k i : ℕ) : ℝ := (t i + t (i+k))/2

/-- **A quiet block.** The bins i-2, …, i+k+2 turn the same way, and the k+1 bins i, …, i+k are
together not longer than lam. -/
def Quiet (m k : ℕ) (lam : ℝ) (t w : ℕ → ℝ) (i : ℕ) : Prop :=
  2 ≤ i ∧ i+k+3 ≤ m ∧ t (i+k+1) - t i ≤ lam ∧
    ((∀ j, i ≤ j+2 → j < i+k+2 → w j < w (j+1)) ∨ ∀ j, i ≤ j+2 → j < i+k+2 → w (j+1) < w j)

/-- The line through the points (mid i, avg i) and (mid (i+1), avg (i+1)). -/
def join (t w : ℕ → ℝ) (k i : ℕ) (x : ℝ) : ℝ :=
  avg t w k i + (x - mid t k i)/(mid t k (i+1) - mid t k i) * (avg t w k (i+1) - avg t w k i)

/-- The point x is between the midpoints i and i+1 of a quiet block. -/
def On (m k : ℕ) (lam : ℝ) (t w : ℕ → ℝ) (i : ℕ) (x : ℝ) : Prop :=
  Quiet m k lam t w i ∧ x ∈ Ico (mid t k i) (mid t k (i+1))

/-- **The pilot.** It is `join` where the bins around x are a quiet block, and the slope of the
string elsewhere. -/
def lines (m k : ℕ) (lam : ℝ) (t w : ℕ → ℝ) (x : ℝ) : ℝ := by
  classical exact
  (if ∃ i ∈ Finset.range m, On m k lam t w i x then 0 else
    ∑ i ∈ Finset.range m, (Ico (t i) (t (i+1))).indicator (fun _ => w i) x) +
  ∑ i ∈ Finset.range m, if On m k lam t w i x then join t w k i x else 0

/-- f is differentiable on (0,1) outside the finite set Z, |f'| ≤ H, and f' has the Lipschitz
constant H on each interval without a point of Z. -/
structure PieceSmooth (f : ℝ → ℝ) (Z : Finset ℝ) (H : ℝ) : Prop where
  H0 : 0 ≤ H
  bdd : ∀ x ∈ Ioo (0:ℝ) 1, x ∉ Z → DifferentiableAt ℝ f x ∧ |deriv f x| ≤ H
  lip : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, (∀ z ∈ Z, z ∉ uIcc x y) →
    |deriv f x - deriv f y| ≤ H * |x-y|

theorem PieceSmooth.ae_notMem (_ : PieceSmooth f Z H) : ∀ᵐ x : ℝ, x ∉ Z :=
  measure_eq_zero_iff_ae_notMem.mp (Z.finite_toSet.measure_zero _)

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

theorem bin_of (hx : x ∈ Ico (0:ℝ) 1) : ∃ j < m, x ∈ Ico (t j) (t (j+1)) := by
  classical
  have hex : ∃ i, x < t (i+1) := ⟨m-1, by rw [Nat.sub_add_cancel T.pos, T.one]; exact hx.2⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (m := m-1) (by rw [Nat.sub_add_cancel T.pos, T.one]; exact hx.2)
    have := T.pos; omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, T.zero]; exact hx.1
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rwa [Nat.sub_add_cancel h0, not_lt] at this

/-- On a quiet block the pilot is the line. -/
theorem lines_on (hi : On m k lam t w i x) : lines m k lam t w x = join t w k i x := by
  classical
  have hmono : ∀ a b, a ≤ b → b+k ≤ m → mid t k a ≤ mid t k b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; rfl
    | succ b _ ih => intro hb; exact (ih (by omega)).trans (mid_lt T (by omega)).le
  have hq := hi.1.2.1
  have hm : i ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  unfold lines
  rw [ite_eq_left ⟨i, hm, hi⟩, zero_add, Finset.sum_eq_single i]
  · exact ite_eq_left hi
  · intro j _ hne
    refine ite_eq_right fun h => ?_
    have hq' := h.1.2.1
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact absurd (h.2.2.trans_le (hmono (j+1) i h3 (by omega))) (not_lt.mpr hi.2.1)
    · exact absurd (hi.2.2.trans_le (hmono (i+1) j h3 (by omega))) (not_lt.mpr h.2.1)
  · exact fun h => absurd hm h

/-- Elsewhere it is the slope of the string. -/
theorem lines_off (h : ∀ i, ¬ On m k lam t w i x) (hi : i < m) (hx : x ∈ Ico (t i) (t (i+1))) :
    lines m k lam t w x = w i := by
  classical
  unfold lines
  rw [ite_eq_right (fun ⟨i, _, h'⟩ => h i h'), Finset.sum_eq_zero (fun i _ => ite_eq_right (h i)),
    add_zero, Finset.sum_eq_single i]
  · rw [indicator_of_mem hx]
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    refine indicator_of_notMem (fun h => ?_) _
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact absurd (h.2.trans_le (T.mono (show j+1 ≤ i from h3))) (not_lt.mpr hx.1)
    · exact absurd (hx.2.trans_le (T.mono (show i+1 ≤ j from h3))) (not_lt.mpr h.1)
  · exact fun h => absurd (Finset.mem_range.mpr hi) h

/-- A quiet block is inside a stretch. -/
theorem Quiet.stretch (h : Quiet m k lam t w i) : ∃ a b, Stretch m w a b ∧ a+2 ≤ i ∧ i+k+2 ≤ b := by
  obtain ⟨h1, h2, -, h4⟩ := h
  obtain ⟨a, b, H, ha, hb⟩ := stretch_at T (i := i) (by omega) (by omega)
  have key (e : ℕ) (e1 : i ≤ e+1) (e2 : e < i+k+2) : ¬ StringSlope.Ext m w e := by
    simp only [StringSlope.Ext, not_or, not_not]
    refine ⟨by omega, by omega, ?_⟩
    rcases h4 with h4 | h4
    · have := h4 (e-1) (by omega) (by omega)
      rw [show e-1+1 = e by omega] at this
      exact iff_of_true this (h4 e (by omega) (by omega))
    · have := h4 (e-1) (by omega) (by omega)
      rw [show e-1+1 = e by omega] at this
      exact iff_of_false this.not_gt (h4 e (by omega) (by omega)).not_gt
  refine ⟨a, b, H, ?_, ?_⟩
  · by_contra h
    exact key a (by omega) (by omega) H.left
  · by_contra h
    exact key b (by omega) (by omega) H.right

/-- **A steep density has quiet blocks.** -/
theorem block_near {p q ρ R : ℝ} (h : Slant f σ c p q) (hf : H1Density f) (hN : SmallNoise f X A r)
    (hT : Tiny A c r ε ρ) (hrR : r ≤ R) (hεR : 2*ε ≤ R^2) (hDR : 2*(1 + 6*(A+1)/c)*R < ρ)
    (hD : D = 2*(1 + 6*(A+1)/c)*r) (hk : ((k:ℝ)+4)*D ≤ ρ) (hlam : 2*((k:ℝ)+4)*D ≤ lam)
    (hx1 : p + 3*ρ ≤ x) (hx2 : x + 3*ρ ≤ q) : ∃ i, On m k lam t w i x := by
  classical
  have hρ : 0 < ρ := hT.r0.trans_le hT.le
  have hx : x ∈ Ico (0:ℝ) 1 := ⟨by linarith [h.p0], by linarith [h.q1]⟩
  have hD0 : 0 < D := by
    have := hT.A0; have := hT.c0; have := hT.r0
    rw [hD]; positivity
  have short {i : ℕ} (hi : i < m) {z : ℝ} (hz : z ∈ Icc (t i) (t (i+1))) (z1 : x - ρ ≤ z)
      (z2 : z ≤ x + ρ) : 0 < i ∧ i+1 < m ∧ t (i+1) - t i ≤ D := by
    rw [hD]
    exact bin_short T h hf hN hT hrR hεR hDR hi hz (by linarith) (by linarith)
  -- the bin of x
  obtain ⟨j, hj, hxj⟩ := bin_of T hx
  have small (l : ℕ) (hl : l ≤ k+4) : (l:ℝ)*D ≤ ρ := by
    refine le_trans ?_ hk
    have : (l:ℝ) ≤ k+4 := by exact_mod_cast hl
    gcongr
  have right : ∀ l, l ≤ k+4 → j+l < m ∧ t (j+l) ≤ x + l*D := by
    intro l
    induction l with
    | zero => intro _; exact ⟨hj, by simpa using hxj.1⟩
    | succ l ih =>
      intro hl
      obtain ⟨i1, i2⟩ := ih (by omega)
      have s1 := small l (by omega)
      have hl0 : 0 ≤ (l:ℝ)*D := by positivity
      have hz : max x (t (j+l)) ∈ Icc (t (j+l)) (t (j+l+1)) := by
        refine ⟨le_max_right _ _, max_le (hxj.2.le.trans (T.mono (by omega))) (T.lt _ i1).le⟩
      obtain ⟨-, b2, b3⟩ := short i1 hz ((by linarith : x - ρ ≤ x).trans (le_max_left _ _))
        (max_le (by linarith) (by linarith))
      refine ⟨b2, ?_⟩
      push_cast; rw [← add_assoc]; linarith
  have left : ∀ l, l ≤ k+4 → l ≤ j ∧ x - l*D ≤ t (j+1-l) := by
    intro l
    induction l with
    | zero => intro _; exact ⟨Nat.zero_le _, by simpa using hxj.2.le⟩
    | succ l ih =>
      intro hl
      obtain ⟨i1, i2⟩ := ih (by omega)
      have s1 := small l (by omega)
      have hl0 : 0 ≤ (l:ℝ)*D := by positivity
      have ej : j - l + 1 = j+1-l := by omega
      have hlt := T.lt (j-l) (by omega)
      rw [ej] at hlt
      have hz : min x (t (j+1-l)) ∈ Icc (t (j-l)) (t (j-l+1)) := by
        rw [ej]
        exact ⟨le_min ((T.mono (by omega)).trans hxj.1) hlt.le, min_le_right _ _⟩
      obtain ⟨b1, -, b3⟩ := short (by omega) hz (le_min (by linarith) (by linarith))
        ((min_le_left _ _).trans (by linarith))
      rw [ej] at b3
      refine ⟨by omega, ?_⟩
      rw [show j+1-(l+1) = j-l by omega]
      push_cast; linarith
  -- the block
  have hjk := (left (k+3) (by omega)).1
  have hjm := (right (k+4) (by omega)).1
  have hex : ∃ i, j-k ≤ i ∧ x < mid t k (i+1) := by
    refine ⟨j, by omega, ?_⟩
    have := T.mono (show j+1 ≤ j+1+k by omega)
    unfold mid; linarith [hxj.2]
  obtain ⟨i1, i2⟩ := Nat.find_spec hex
  have i3 : Nat.find hex ≤ j := Nat.find_min' hex (by
    refine ⟨by omega, ?_⟩
    have := T.mono (show j+1 ≤ j+1+k by omega)
    unfold mid; linarith [hxj.2])
  have i4 : mid t k (Nat.find hex) ≤ x := by
    rcases i1.eq_or_lt with e | e
    · rw [← e]
      have := T.mono (show j-k ≤ j by omega)
      unfold mid; rw [show j-k+k = j by omega]; linarith [hxj.1]
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      by_contra! h'
      exact this ⟨by omega, h'⟩
  set i := Nat.find hex
  refine ⟨i, ⟨by omega, by omega, ?_, ?_⟩, i4, i2⟩
  · have g1 := (right (k+1) (by omega)).2
    have g2 := (left (k+1) (by omega)).2
    have g3 := T.mono (show i+k+1 ≤ j+(k+1) by omega)
    have g4 := T.mono (show j+1-(k+1) ≤ i by omega)
    rw [show j+1-(k+1) = j-k by omega] at g2 g4
    push_cast at g1 g2
    refine le_trans ?_ hlam
    have : ((k:ℝ)+1)*D ≤ (k+4)*D := by gcongr; norm_num
    linarith
  · have key (l : ℕ) (l1 : i ≤ l+2) (l2 : l < i+k+2) : σ * w l < σ * w (l+1) := by
      have g1 := (right (k+3) (by omega)).2
      have g2 := (left (k+3) (by omega)).2
      have g3 := T.mono (show l+1 ≤ j+(k+3) by omega)
      have g4 := T.mono (show j+1-(k+3) ≤ l+1 by omega)
      have g5 := small (k+3) (by omega)
      exact turn_right T h hf hN hT (by omega) (by linarith) (by linarith)
    rcases h.sign with e | e
    · refine .inl fun l l1 l2 => ?_
      have := key l l1 l2; rw [e] at this; linarith
    · refine .inr fun l l1 l2 => ?_
      have := key l l1 l2; rw [e] at this; linarith

/-! ### The error of an average -/

variable (hf : H1Density f) (h : PieceSmooth f Z H)
include hf h

theorem slope_int (hu : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : ∫ y in p..q, |deriv f y| ≤ H * (q-p) := by
  have h1 : ∫ y in p..q, |deriv f y| ≤ ∫ _ in p..q, H := by
    refine intervalIntegral.integral_mono_ae_restrict hpq (deriv_int hf hu hpq hq).abs
      intervalIntegrable_const ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [h.ae_notMem] with y hy hy'
    exact (h.bdd y ⟨hu.trans_lt hy'.1, hy'.2.trans_le hq⟩ hy).2
  refine h1.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem bend_int (hu : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (hx : x ∈ Icc p q) (hx' : x ∈ Ioo (0:ℝ) 1)
    (hZ : ∀ z ∈ Z, z ∉ Icc p q) : ∫ y in p..q, |deriv f y - deriv f x| ≤ H * (q-p)^2 := by
  have h1 : ∫ y in p..q, |deriv f y - deriv f x| ≤ ∫ _ in p..q, H*(q-p) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hpq
      ((deriv_int hf hu hpq hq).sub intervalIntegrable_const).abs
      intervalIntegrable_const fun y hy => by
        refine (h.lip y ⟨hu.trans_lt hy.1, hy.2.trans_le hq⟩ x hx' fun z hz hz' => hZ z hz
          (uIcc_subset_Icc ⟨hy.1.le, hy.2.le⟩ hx hz')).trans (mul_le_mul_of_nonneg_left ?_ h.H0)
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  refine h1.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **The error of an average of k bins.** -/
theorem avg_err (H' : Stretch m w a b) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M) (hn : 3 ≤ n) (hnM : 2*M ≤ n)
    (hinj : Function.Injective X) (hX : GridErr f n X) (hR : NoRun f k n X)
    (hK : 81*M*Real.log n < k) (h1 : a+2 ≤ i) (h2 : i+k+1 ≤ b) (hη : 0 ≤ η)
    (hκ : 2048*M^2*H^2*(Real.log n^3/((n:ℝ)^2*k)) ≤ η^6) :
    |avg t w k i - (∫ x in t i..t (i+k), f x)/(t (i+k) - t i)| ≤ 40*M*η := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have hK0 : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hK
  have hk : 0 < k := by exact_mod_cast hK0
  have hbm := H'.lt_m
  have hu := (knot_mem T (i := i) (by omega)).1
  have hv := (knot_mem T (i := i+k) (by omega)).2
  have huv : t i < t (i+k) := T.strict (by omega) (by omega)
  have hw : 0 < t (i+k) - t i := sub_pos.mpr huv
  have hcnt := stretch_cnt T H' (u := t i) (v := t (i+k)) (c := i) (K := k) (by omega) (by omega)
    le_rfl le_rfl
  have h3 := noise_run hf hM hM1 hn hnM hX hR hK (dir_or w a) hu huv hv
    (fun u' v' q1 q2 => stretch_run T H' hinj (c := i) (K := k) (by omega) (by omega) q1 q2) hcnt
    (A := H) fun u' v' q1 q2 q3 q4 => slope_int T hf h q1 (q2.trans (huv.le.trans q3)) q4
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
      _ ≤ (128*(Real.log n/k)*H^2) * (4*(M*ℓ*lam)/ℓ)^2 := by gcongr
      _ = _ := by simp only [lam]; field_simp; ring
  have h7 : errBound n P/ℓ ≤ η := le_of_pow_le_pow_left₀ (by norm_num) hη h6
  -- the string at the two ends
  have t1 := touch T H' (i := i) (by omega) (by omega)
  have t2 := touch T H' (i := i+k) (by omega) (by omega)
  obtain ⟨e, he⟩ := wall_gam f X (dir w a)
  rw [avg_eq T (by omega), t1, t2, he, he, ← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have h8 := (gam_le_gapErr (f := f) (X := X) (y := t i) (z := t (i+k)) e e).trans
    (hX.gapErr hf hM hM1 hn hu huv.le hv)
  have h9 := prim_diff hf hu huv.le hv
  rw [div_le_iff₀ hw] at h7
  have e1 : prim f (t (i+k)) + gam f X e (t (i+k)) + dir w a*ε -
      (prim f (t i) + gam f X e (t i) + dir w a*ε) - P =
      gam f X e (t (i+k)) - gam f X e (t i) := by linarith
  rw [e1]
  calc _ ≤ 40*M*errBound n P := h8
    _ ≤ 40*M*(η*ℓ) := by gcongr
    _ = _ := by ring

/-! ### The error of the lines -/

/-- **The distance to the density on a quiet block.** κ is the error of an average. -/
theorem join_err (hQ : On m k lam t w i x) (hk : 0 < k)
    (hκ : ∀ l, i ≤ l → l ≤ i+1 →
      |avg t w k l - (∫ x in t l..t (l+k), f x)/(t (l+k) - t l)| ≤ κ) (hx : x ∈ Ioo (0:ℝ) 1) :
    |join t w k i x - f x| ≤ κ + H*lam^2 ∨
      ((∃ z ∈ Z, |x-z| ≤ lam) ∧ |join t w k i x - f x| ≤ κ + H*lam) := by
  classical
  obtain ⟨⟨h1, h2, h3, -⟩, hi⟩ := hQ
  have hH := h.H0
  have m1 := (mid_mem T (i := i) (k := k) (by omega)).1
  have m2 := (mid_mem T (i := i+1) (k := k) (by omega)).2
  have hxx : x ∈ Icc (t i) (t (i+k+1)) := by
    rw [show i+1+k = i+k+1 by omega] at m2
    exact ⟨m1.trans hi.1, hi.2.le.trans m2⟩
  have hp := (knot_mem T (i := i) (by omega)).1
  have hq := (knot_mem T (i := i+k+1) (by omega)).2
  have hl0 : 0 ≤ t (i+k+1) - t i := by linarith [hxx.1, hxx.2]
  have hgap : 0 < mid t k (i+1) - mid t k i := sub_pos.mpr (mid_lt T (by omega))
  obtain ⟨q, hq'⟩ : ∃ q, q = (x - mid t k i)/(mid t k (i+1) - mid t k i) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq']; exact div_nonneg (sub_nonneg.mpr hi.1) hgap.le
  have q1 : q ≤ 1 := by rw [hq', div_le_one hgap]; linarith [hi.2]
  have q2 : q*(mid t k (i+1) - mid t k i) = x - mid t k i := by
    rw [hq', div_mul_cancel₀ _ hgap.ne']
  -- a drift c' and the error E of the two averages against the line with this drift
  have both {c' E : ℝ} (g2 : ∫ y in t i..t (i+k+1), |deriv f y - c'| ≤ E) :
      |join t w k i x - f x| ≤ κ + E := by
    have near {l : ℕ} (l1 : i ≤ l) (l2 : l ≤ i+1) :
        |avg t w k l - (f x + c'*(mid t k l - x))| ≤ κ + E := by
      have g1 := mean_move hf hp hq (T.mono l1) (T.strict (show l < l+k by omega) (by omega))
        (T.mono (by omega : l+k ≤ i+k+1)) hxx c'
      calc |avg t w k l - (f x + c'*(mid t k l - x))| =
          |(avg t w k l - (∫ x in t l..t (l+k), f x)/(t (l+k) - t l)) +
            ((∫ x in t l..t (l+k), f x)/(t (l+k) - t l) - c'*((t l + t (l+k))/2) - (f x - c'*x))| := by
            unfold mid; congr 1; ring
        _ ≤ _ + _ := abs_add_le _ _
        _ ≤ _ := by linarith [hκ l l1 l2]
    have n1 := abs_le.mp (near le_rfl (Nat.le_succ i))
    have n2 := near (Nat.le_succ i) le_rfl
    rw [Nat.succ_eq_add_one] at n2
    replace n2 := abs_le.mp n2
    unfold join
    rw [← hq']
    have e : avg t w k i + q*(avg t w k (i+1) - avg t w k i) - f x =
        (1-q)*(avg t w k i - (f x + c'*(mid t k i - x))) +
          q*(avg t w k (i+1) - (f x + c'*(mid t k (i+1) - x))) := by
      linear_combination c'*q2
    rw [e, abs_le]
    constructor <;> nlinarith [mul_nonneg q0 (sub_nonneg.mpr n1.1), mul_nonneg q0 (sub_nonneg.mpr n1.2)]
  by_cases hZ : ∀ z ∈ Z, z ∉ Icc (t i) (t (i+k+1))
  · left
    exact both ((bend_int T hf h hp (hxx.1.trans hxx.2) hq hxx hx hZ).trans (by gcongr))
  · right
    push Not at hZ
    obtain ⟨z, hz, hz'⟩ := hZ
    refine ⟨⟨z, hz, ?_⟩, both (c' := 0) ?_⟩
    · rw [abs_le]; constructor <;> linarith [hxx.1, hxx.2, hz'.1, hz'.2]
    · simp only [sub_zero]
      exact (slope_int T hf h hp (hxx.1.trans hxx.2) hq).trans (by gcongr)

end

end OracleCount.StringLines
