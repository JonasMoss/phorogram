module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# Two stationary rows of bins with the same contents are close

`T 0 = 0 < T 1 < … < T r = 1` are the places of the knots, and `q i` is the share of the
observations in the bin from `T i` to `T (i+1)`. The density has the slope at most 1/100, and all
heights are close to 1. If two rows with the same `q` cannot be improved by a move to each other,
one for the density `g` and one for `g'`, then their knots are as close as the densities
(`close_rows`). So for `g = g'` they are equal.

Along the segment between two rows the loss is `Σ q²/h`, which is strictly convex, up to terms
with the slope of the density.
-/

open Set
noncomputable section
@[expose] public section
namespace CantorBins.Bumps

/-- The integral of `g` from 0 to `x`. -/
def prim (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, g t

/-- The mean of `g` on `[a,b]`. -/
def mean (g : ℝ → ℝ) (a b : ℝ) : ℝ := (∫ t in a..b, g t) / (b - a)

/-- Integrable, with slope at most 1/100 on [0,1]. -/
structure Mild (g : ℝ → ℝ) : Prop where
  integrable : MeasureTheory.Integrable g
  slope : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ 1 / 100 * |x - y|

variable {g g' : ℝ → ℝ} {a b a' b' c d δ M : ℝ} {T T' q : ℕ → ℝ} {r : ℕ}

theorem mean_near (hg : MeasureTheory.Integrable g) (hab : a < b)
    (h : ∀ x ∈ Icc a b, |g x - c| ≤ δ) : |mean g a b - c| ≤ δ := by
  have hl : 0 < b - a := sub_pos.2 hab
  have e : mean g a b - c = (∫ t in a..b, (g t - c)) / (b - a) := by
    rw [intervalIntegral.integral_sub hg.intervalIntegrable intervalIntegrable_const, mean]
    simp only [intervalIntegral.integral_const, smul_eq_mul]; field_simp
  rw [e, abs_div, abs_of_pos hl, div_le_iff₀ hl]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := δ)
    (f := fun t => g t - c) fun x hx => by
      rw [uIoc_of_le hab.le] at hx; exact h x ⟨hx.1.le, hx.2⟩
  rwa [abs_of_pos hl] at this

theorem mean_unit (g : ℝ → ℝ) (hab : a < b) :
    mean g a b = ∫ u in (0 : ℝ)..1, g (a + (b - a) * u) := by
  have hl : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [intervalIntegral.integral_comp_add_mul _ hl]
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul, mean]
  field_simp

theorem mean_mean (hg : Mild g) (hg' : Mild g') (h : ∀ x ∈ Icc (0 : ℝ) 1, |g' x - g x| ≤ δ)
    (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) (h0' : 0 ≤ a') (hab' : a' < b') (h1' : b' ≤ 1)
    (ha : |a' - a| ≤ M) (hb : |b' - b| ≤ M) : |mean g' a' b' - mean g a b| ≤ δ + 1 / 100 * M := by
  rw [mean_unit g hab, mean_unit g' hab']
  have ii {g : ℝ → ℝ} (hg : Mild g) {a b : ℝ} (hab : a < b) :
      IntervalIntegrable (fun u => g (a + (b - a) * u)) MeasureTheory.volume 0 1 :=
    (MeasureTheory.Integrable.comp_mul_left'
      (MeasureTheory.Integrable.comp_add_left hg.integrable a)
      (sub_pos.2 hab).ne').intervalIntegrable
  rw [← intervalIntegral.integral_sub (ii hg' hab') (ii hg hab)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := δ + 1 / 100 * M) (f := fun u => g' (a' + (b' - a') * u) - g (a + (b - a) * u))
    fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      have k1 : a' + (b' - a') * u ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have k2 : a + (b - a) * u ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have k3 := abs_add_le (g' (a' + (b' - a') * u) - g (a' + (b' - a') * u))
        (g (a' + (b' - a') * u) - g (a + (b - a) * u))
      rw [sub_add_sub_cancel] at k3
      have k4 : |a' + (b' - a') * u - (a + (b - a) * u)| ≤ M := by
        rw [abs_le] at *
        constructor <;> nlinarith [hu.1, hu.2]
      exact k3.trans (add_le_add (h _ k1) ((hg.slope _ k1 _ k2).trans (by linarith)))
  simpa using this

/-! ### One bin -/

/-- The derivative of the loss of one bin, if its ends move with the speeds `c` and `d`. -/
def push (g : ℝ → ℝ) (a b q c d : ℝ) : ℝ :=
  -2 * (q / (b - a)) * (g b * d - g a * c) -
    ((q / (b - a)) ^ 2 - 2 * (q / (b - a)) * mean g a b) * (d - c)

/-- **One bin.** The terms with `w` are later summed by parts. -/
theorem push_bin (hg : Mild g) (hg' : Mild g') (h : ∀ x ∈ Icc (0 : ℝ) 1, |g' x - g x| ≤ δ)
    (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) (h0' : 0 ≤ a') (hab' : a' < b') (h1' : b' ≤ 1)
    (ha : |a' - a| ≤ M) (hb : |b' - b| ≤ M) {q : ℝ}
    (hq : 9 / 10 ≤ q / (b - a)) (hq1 : q / (b - a) ≤ 11 / 10) (hq' : 9 / 10 ≤ q / (b' - a')) :
    8 / 5 * ((b' - b - (a' - a)) ^ 2 / (b - a)) -
        |b' - b - (a' - a)| * (9 / 100 * M + 11 / 5 * δ) -
        2 * (q / (b - a)) * ((g' b' - g b) * (b' - b) - (g' a' - g a) * (a' - a)) ≤
      push g' a' b' q (a' - a) (b' - b) - push g a b q (a' - a) (b' - b) := by
  have hl : 0 < b - a := sub_pos.2 hab
  have hl' : 0 < b' - a' := sub_pos.2 hab'
  set H := q / (b - a) with hH
  set H' := q / (b' - a') with hH'
  set Δ := b' - b - (a' - a) with hΔ
  have eH : H * (b - a) = H' * (b' - a') := by rw [hH, hH']; field_simp
  have hd : b' - a' = b - a + Δ := by rw [hΔ]; ring
  have hdiff : H - H' = H' * Δ / (b - a) := by
    rw [eq_div_iff hl.ne']; rw [hd] at eH; linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  have ma : a' ∈ Icc (0 : ℝ) 1 := ⟨h0', hab'.le.trans h1'⟩
  have mb : b' ∈ Icc (0 : ℝ) 1 := ⟨h0'.trans hab'.le, h1'⟩
  have m1 := mean_mean hg hg' h h0 hab h1 h0' hab' h1' ha hb
  have m2 : |mean g' a' b' - g' b'| ≤ 1 / 100 * (b' - a') := mean_near hg'.integrable hab'
    fun x hx => (hg'.slope x ⟨h0'.trans hx.1, hx.2.trans h1'⟩ b' mb).trans (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1])
  have m3 : |g' b' - g' a'| ≤ 1 / 100 * (b' - a') := (hg'.slope b' mb a' ma).trans (by
    rw [abs_of_pos hl'])
  have hΔM : |Δ| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  -- the bracket for the row `T'`
  set K := Δ * (mean g' a' b' - g' b') - (g' b' - g' a') * (a' - a) with hK
  have hKb : |K| ≤ 1 / 100 * (b' - a') * (3 * M) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have k1 := mul_le_mul hΔM m2 (abs_nonneg _) (by positivity)
    have k2 := mul_le_mul m3 ha (abs_nonneg _) (by positivity)
    linarith
  have e : push g' a' b' q (a' - a) (b' - b) - push g a b q (a' - a) (b' - b) =
      H' * (H + H') * (Δ ^ 2 / (b - a)) - 2 * (H' * Δ / (b - a) * K) +
        2 * H * (Δ * (mean g' a' b' - mean g a b)) -
        2 * H * ((g' b' - g b) * (b' - b) - (g' a' - g a) * (a' - a)) := by
    have e1 : push g' a' b' q (a' - a) (b' - b) - push g a b q (a' - a) (b' - b) =
        (H - H') * (H + H') * Δ - 2 * ((H - H') * K) + 2 * H * (Δ * (mean g' a' b' - mean g a b)) -
        2 * H * ((g' b' - g b) * (b' - b) - (g' a' - g a) * (a' - a)) := by
      simp only [push, ← hH, ← hH', hK]; rw [hΔ]; ring
    rw [e1, hdiff]; ring
  rw [e]
  have b1 : 8 / 5 * (Δ ^ 2 / (b - a)) ≤ H' * (H + H') * (Δ ^ 2 / (b - a)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have b2 : |H' * Δ / (b - a) * K| ≤ |Δ| * (33 / 10 * (1 / 100 * M)) := by
    have hH0 : 0 < H' := by linarith
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hH0, abs_of_pos hl]
    calc _ ≤ H' * |Δ| / (b - a) * (1 / 100 * (b' - a') * (3 * M)) := by gcongr
      _ = (H' * (b' - a')) / (b - a) * (|Δ| * (3 * (1 / 100 * M))) := by ring
      _ = H * (|Δ| * (3 * (1 / 100 * M))) := by rw [← eH, mul_div_assoc, div_self hl.ne', mul_one]
      _ ≤ 11 / 10 * (|Δ| * (3 * (1 / 100 * M))) := by gcongr
      _ = _ := by ring
  have b3 : |H * (Δ * (mean g' a' b' - mean g a b))| ≤ 11 / 10 * (|Δ| * (δ + 1 / 100 * M)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith)]
    gcongr
  have b2' := (abs_le.1 b2).2
  have b3' := (abs_le.1 b3).1
  have : 0 ≤ |Δ| * M := by positivity
  linarith

/-! ### Rows -/

/-- A row of bins on [0,1] with heights near 1 whose jumps have a small sum. -/
structure Row (T q : ℕ → ℝ) (r : ℕ) : Prop where
  zero : T 0 = 0
  one : T r = 1
  lt : ∀ i < r, T i < T (i + 1)
  low : ∀ i < r, 9 / 10 ≤ q i / (T (i + 1) - T i)
  high : ∀ i < r, q i / (T (i + 1) - T i) ≤ 11 / 10
  jumps : ∑ i ∈ Finset.range (r - 1),
    |q (i + 1) / (T (i + 2) - T (i + 1)) - q i / (T (i + 1) - T i)| ≤ 1 / 10

theorem Row.mem (h : Row T q r) {i : ℕ} (hi : i ≤ r) : T i ∈ Icc (0 : ℝ) 1 := by
  have mono : ∀ j ≤ r, ∀ i ≤ j, T i ≤ T j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.le_succ_iff.1 hi with h1 | rfl
      · exact (ih (by omega) i h1).trans (h.lt j (by omega)).le
      · exact le_rfl
  exact ⟨h.zero ▸ mono i hi 0 (Nat.zero_le _), h.one ▸ mono r le_rfl i hi⟩

theorem by_parts (H w : ℕ → ℝ) (r : ℕ) : ∑ i ∈ Finset.range (r + 1), H i * (w (i + 1) - w i) =
    H r * w (r + 1) - H 0 * w 0 - ∑ i ∈ Finset.range r, (H (i + 1) - H i) * w (i + 1) := by
  induction r with
  | zero => simp; ring
  | succ r ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ r]; ring

/-- The derivative of the loss of a row `T` in the direction of `T'`. -/
def drive (g : ℝ → ℝ) (T T' q : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, push g (T i) (T (i + 1)) (q i) (T' i - T i) (T' (i + 1) - T (i + 1))

theorem drive_swap (g : ℝ → ℝ) (T T' q : ℕ → ℝ) (r : ℕ) : drive g T' T q r = -∑ i ∈ Finset.range r,
    push g (T' i) (T' (i + 1)) (q i) (T' i - T i) (T' (i + 1) - T (i + 1)) := by
  rw [drive, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [push]; ring

/-- **Stationary rows are close.** -/
theorem close_rows (hg : Mild g) (hg' : Mild g') (hδ : 0 ≤ δ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |g' x - g x| ≤ δ) (hT : Row T q r) (hT' : Row T' q r)
    (h1 : 0 ≤ drive g T T' q r) (h2 : 0 ≤ drive g' T' T q r) : ∀ i ≤ r, |T' i - T i| ≤ 3 * δ := by
  set Δ : ℕ → ℝ := fun i => T' (i + 1) - T (i + 1) - (T' i - T i)
  set S := ∑ i ∈ Finset.range r, |Δ i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM (i : ℕ) (hi : i ≤ r) : |T' i - T i| ≤ S := by
    have : T' i - T i = ∑ j ∈ Finset.range i, Δ j := by
      rw [Finset.sum_range_sub fun i => T' i - T i, hT.zero, hT'.zero]; simp
    rw [this]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hi) fun _ _ _ => abs_nonneg _)
  suffices S ≤ 3 * δ from fun i hi => (hM i hi).trans this
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := hT.one; rw [h0, hT.zero] at this; norm_num at this
  set H : ℕ → ℝ := fun i => q i / (T (i + 1) - T i)
  set w : ℕ → ℝ := fun i => (g' (T' i) - g (T i)) * (T' i - T i)
  -- the sum over the bins
  have key : ∑ i ∈ Finset.range (r + 1), (8 / 5 * (Δ i ^ 2 / (T (i + 1) - T i)) -
      |Δ i| * (9 / 100 * S + 11 / 5 * δ) - 2 * (H i * (w (i + 1) - w i))) ≤ 0 := by
    rw [drive_swap] at h2
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (by
      rw [Finset.sum_sub_distrib]; rw [drive] at h1; linarith : ∑ i ∈ Finset.range (r + 1),
        (push g' (T' i) (T' (i + 1)) (q i) (T' i - T i) (T' (i + 1) - T (i + 1)) -
          push g (T i) (T (i + 1)) (q i) (T' i - T i) (T' (i + 1) - T (i + 1))) ≤ 0)
    have hi := Finset.mem_range.1 hi
    have := push_bin hg hg' h (hT.mem hi.le).1 (hT.lt i hi) (hT.mem hi).2 (hT'.mem hi.le).1
      (hT'.lt i hi) (hT'.mem hi).2 (hM i hi.le) (hM (i + 1) hi) (hT.low i hi) (hT.high i hi)
      (hT'.low i hi)
    rw [← mul_assoc 2]
    exact this
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, by_parts] at key
  have w0 : w 0 = 0 := by simp [w, hT.zero, hT'.zero]
  have w1 : w (r + 1) = 0 := by simp [w, hT.one, hT'.one]
  have hw (i : ℕ) (hi : i ≤ r + 1) : |w i| ≤ (δ + 1 / 100 * S) * S := by
    rw [abs_mul]
    refine mul_le_mul ?_ (hM i hi) (abs_nonneg _) (by positivity)
    have k := abs_add_le (g' (T' i) - g (T' i)) (g (T' i) - g (T i))
    rw [sub_add_sub_cancel] at k
    exact k.trans (add_le_add (h _ (hT'.mem hi))
      ((hg.slope _ (hT'.mem hi) _ (hT.mem hi)).trans (by linarith [hM i hi])))
  have hj : |∑ i ∈ Finset.range r, (H (i + 1) - H i) * w (i + 1)| ≤
      1 / 10 * ((δ + 1 / 100 * S) * S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans
      ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right hT.jumps (by positivity))))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw _ (by have := Finset.mem_range.1 hi; omega)) (abs_nonneg _)
  have hC : S ^ 2 ≤ ∑ i ∈ Finset.range (r + 1), Δ i ^ 2 / (T (i + 1) - T i) := by
    have k := Finset.sq_sum_div_le_sum_sq_div (Finset.range (r + 1)) (fun i => |Δ i|)
      (g := fun i => T (i + 1) - T i) fun i hi => sub_pos.2 (hT.lt i (Finset.mem_range.1 hi))
    rw [Finset.sum_range_sub, hT.one, hT.zero, sub_zero, div_one] at k
    simpa only [sq_abs] using k
  rw [w0, w1] at key
  have hj' := (abs_le.1 hj).1
  by_contra! hlt
  have hSp : 0 < S := by linarith
  have : S * δ ≤ S * (S / 3) := by gcongr; linarith
  nlinarith

end CantorBins.Bumps
