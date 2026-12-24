module

public import StringSlope.Chain
public import StringSlope.Events
public import TautString.NoiseDefs
import Mathlib.Tactic

/-! # The slope of the taut string

The string has knots t 0 = 0 < … < t m = 1 and slopes w. A piece is extreme (`Ext`) if it is the
first, the last, a local maximum or a local minimum of w. Between two consecutive extreme pieces a
and b (`Stretch`) the string is convex or concave. The stretch runs from the middle of the piece a
to the middle of the piece b, but from 0 if a is the first piece and to 1 if b is the last one. The
knots cut it into parts a, …, b.

`stringSlope X k z m t w`: on part j of a stretch, take the window of 2k+1 parts around j, moved so
that it is in the stretch, or the whole stretch if it has fewer parts. Fit a line to the empirical
distribution in the window by the first Legendre moment, add z standard errors in the direction of
the stretch, and set the slope to zero if it has the wrong sign. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString

variable {n k m a b i j : ℕ} {X : Fin n → ℝ} {f S : ℝ → ℝ} {t w : ℕ → ℝ} {ε e u v x z : ℝ}

/-- The piece i is the first, the last, a local maximum or a local minimum. -/
def Ext (m : ℕ) (w : ℕ → ℝ) (i : ℕ) : Prop :=
  i = 0 ∨ i+1 = m ∨ ¬ (w (i-1) < w i ↔ w i < w (i+1))

/-- a and b are consecutive extreme pieces. -/
structure Stretch (m : ℕ) (w : ℕ → ℝ) (a b : ℕ) : Prop where
  lt : a < b
  lt_m : b < m
  left : Ext m w a
  right : Ext m w b
  inner : ∀ c, a < c → c < b → ¬ Ext m w c

/-- 1 if the slopes increase from a to b, and -1 if they decrease. -/
def dir (w : ℕ → ℝ) (a : ℕ) : ℝ := by classical exact if w a < w (a+1) then 1 else -1

/-- The left end of the stretch. -/
def lo (t : ℕ → ℝ) (a : ℕ) : ℝ := if a = 0 then 0 else (t a + t (a+1))/2

/-- The right end of the stretch. -/
def hi (m : ℕ) (t : ℕ → ℝ) (b : ℕ) : ℝ := if b+1 = m then 1 else (t b + t (b+1))/2

/-- The cuts of the stretch. Part j is from `cut m t a b j` to `cut m t a b (j+1)`. -/
def cut (m : ℕ) (t : ℕ → ℝ) (a b j : ℕ) : ℝ :=
  if j ≤ a then lo t a else if b < j then hi m t b else t j

/-- The first part in the window around j. -/
def winL (k a b j : ℕ) : ℕ := max a (min (j-k) (b-2*k))

/-- The first part after the window around j. -/
def winR (k a b j : ℕ) : ℕ := min (b+1) (winL k a b j + 2*k+1)

/-- The slope of the line that is fitted to the sample in [u,v]. -/
def fit (X : Fin n → ℝ) (u v : ℝ) : ℝ :=
  12/(v-u)^3 * ((∑ i, (Icc u v).indicator (fun x => x - (u+v)/2) (X i))/n)

/-- Its standard error. -/
def se (X : Fin n → ℝ) (u v : ℝ) : ℝ := √(12 * (cnt X u v / n) / n) / (v-u)^2

/-- The fitted slope plus z standard errors in the direction s, or zero if the sign is wrong. -/
def signed (X : Fin n → ℝ) (s z u v : ℝ) : ℝ := s * max 0 (s * fit X u v + z * se X u v)

/-- **The slope of the taut string.** -/
def stringSlope (X : Fin n → ℝ) (k : ℕ) (z : ℝ) (m : ℕ) (t w : ℕ → ℝ) (x : ℝ) : ℝ := by
  classical exact
  ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ∑ j ∈ Finset.range m,
    if Stretch m w a b ∧ a ≤ j ∧ j ≤ b ∧ x ∈ Ico (cut m t a b j) (cut m t a b (j+1)) then
      signed X (dir w a) z (cut m t a b (winL k a b j)) (cut m t a b (winR k a b j)) else 0

/-! ### Windows -/

theorem win_spec (h1 : a ≤ j) (h2 : j ≤ b) : a ≤ winL k a b j ∧ winL k a b j ≤ j ∧
    j < winR k a b j ∧ winR k a b j ≤ b+1 ∧ winR k a b j ≤ winL k a b j + 2*k+1 ∧
    ((winL k a b j = a ∧ winR k a b j = b+1) ∨ winR k a b j = winL k a b j + 2*k+1) := by
  unfold winR winL; omega

theorem dir_or (w : ℕ → ℝ) (a : ℕ) : dir w a = 1 ∨ dir w a = -1 := by
  classical unfold dir; split_ifs <;> simp

theorem dir_sq (w : ℕ → ℝ) (a : ℕ) : dir w a * dir w a = 1 := by
  rcases dir_or w a with h | h <;> rw [h] <;> norm_num

/-- The wall that the string touches in the stretch. -/
def wall (X : Fin n → ℝ) (s : ℝ) : ℝ → ℝ := by
  classical exact if s = 1 then loCdf X else upCdf X

theorem wall_one : wall X 1 = loCdf X := by simp [wall]
theorem wall_neg : wall X (-1) = upCdf X := by
  rw [wall, ite_eq_right (by norm_num)]

section taut
set_option linter.unusedSectionVars false
variable (T : Taut (upCdf X) (loCdf X) S ε m t w) (H : Stretch m w a b)
include T

theorem step (hi : i < m) : S (t (i+1)) - S (t i) = w i * (t (i+1) - t i) := by
  have := T.lin i hi (t (i+1)) ⟨(T.lt i hi).le, le_rfl⟩
  linarith

theorem knot_mem (hi : i ≤ m) : t i ∈ Icc (0:ℝ) 1 :=
  ⟨T.zero ▸ T.mono (Nat.zero_le i), T.one ▸ T.mono hi⟩

/-- The string does not cross the wall. -/
theorem wall_side {s : ℝ} (hs : s = 1 ∨ s = -1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ s * (wall X s x - S x) + ε := by
  have := T.low x hx
  have := T.high x hx
  rcases hs with rfl | rfl
  · rw [wall_one]; linarith
  · rw [wall_neg]; linarith

include H

theorem dir_step (h1 : a ≤ i) (h2 : i < b) : dir w a * w i < dir w a * w (i+1) := by
  have key : ∀ i, a ≤ i → i < b → (w a < w (a+1) ↔ w i < w (i+1)) := by
    intro i h1
    induction i, h1 using Nat.le_induction with
    | base => intro _; rfl
    | succ i h1 ih =>
      intro h2
      have h3 := H.inner (i+1) (by omega) h2
      simp only [Ext, not_or, not_not, Nat.add_sub_cancel] at h3
      exact (ih (by omega)).trans h3.2.2
  have h3 := key i h1 h2
  have h4 := T.turn i (by have := H.lt_m; omega)
  unfold dir
  split_ifs with h
  · simpa using h3.mp h
  · have h5 := mt h3.mpr h
    rcases h4 with h4 | h4
    · exact absurd h4.1 h5
    · linarith [h4.1]

theorem dir_mono (h1 : a ≤ i) (h2 : i < j) (h3 : j ≤ b) : dir w a * w i < dir w a * w j := by
  induction j, h2 using Nat.le_induction with
  | base => exact dir_step T H h1 (by omega)
  | succ j h2 ih => exact (ih (by omega)).trans (dir_step T H (by omega) (by omega))

/-- The string touches the wall at the knots in the stretch. -/
theorem touch (h1 : a < i) (h2 : i ≤ b) : S (t i) = wall X (dir w a) (t i) + dir w a * ε := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l+1 := ⟨i-1, by omega⟩
  have h3 := dir_step T H (i := l) (by omega) (by omega)
  have h4 := T.turn l (by have := H.lt_m; omega)
  rcases dir_or w a with h | h <;> rw [h] at h3 ⊢
  · rw [wall_one]
    rcases h4 with h4 | h4
    · linarith [h4.2]
    · linarith [h4.1]
  · rw [wall_neg]
    rcases h4 with h4 | h4
    · linarith [h4.1]
    · linarith [h4.2]

theorem wall_step (h1 : a < i) (h2 : i < b) :
    wall X (dir w a) (t (i+1)) - wall X (dir w a) (t i) = w i * (t (i+1) - t i) := by
  have h3 := step T (i := i) (by have := H.lt_m; omega)
  rw [touch T H h1 h2.le, touch T H (i := i+1) (by omega) (by omega)] at h3
  linarith

theorem wall_mono' : Monotone (wall X (dir w a)) := by
  rcases dir_or w a with h | h <;> rw [h]
  · rw [wall_one]; exact loCdf_mono X
  · rw [wall_neg]; exact upCdf_mono X

theorem w_nonneg (h1 : a < i) (h2 : i < b) : 0 ≤ w i := by
  have h3 := wall_step T H h1 h2
  have h4 := T.lt i (by have := H.lt_m; omega)
  have h5 := wall_mono' T H h4.le
  by_contra! h6
  nlinarith

theorem w_pos (h1 : a + 2 ≤ i) (h2 : i + 2 ≤ b) : 0 < w i := by
  have h3 := dir_mono T H (i := i-1) (j := i) (by omega) (by omega) (by omega)
  have h4 := dir_mono T H (i := i) (j := i+1) (by omega) (by omega) (by omega)
  have h5 := w_nonneg T H (i := i-1) (by omega) (by omega)
  have h6 := w_nonneg T H (i := i+1) (by omega) (by omega)
  rcases dir_or w a with h | h <;> rw [h] at h3 h4 <;> linarith

theorem knot_obs (h1 : a + 2 ≤ i) (h2 : i + 1 ≤ b) : ∃ l, X l = t i := by
  refine obs_of_lt ?_
  have hm := H.lt_m
  have ht := touch T H (i := i) (by omega) (by omega)
  have hi1 := knot_mem T (i := i) (by omega)
  have hi2 := knot_mem T (i := i+1) (by omega)
  have hi0 := knot_mem T (i := i-1) (by omega)
  have l1 := T.lt i (by omega)
  have l0 := T.lt (i-1) (by omega)
  rw [show i-1+1 = i by omega] at l0
  rcases dir_or w a with h | h <;> rw [h] at ht
  · rw [wall_one] at ht
    have h3 : 0 < w i := by
      have h3 := dir_mono T H (i := i-1) (j := i) (by omega) (by omega) (by omega)
      have h5 := w_nonneg T H (i := i-1) (by omega) (by omega)
      rw [h] at h3; linarith
    obtain ⟨x, ⟨h4, -⟩, h5⟩ := ((upCdf_right X (t i)).and (Ioo_mem_nhdsGT l1)).exists
    have h6 := T.lin i (by omega) x ⟨h5.1.le, h5.2.le⟩
    have h7 := T.high x ⟨hi1.1.trans h5.1.le, h5.2.le.trans hi2.2⟩
    rw [← h4]
    nlinarith [mul_pos h3 (sub_pos.mpr h5.1)]
  · rw [wall_neg] at ht
    have h3 : 0 < w (i-1) := by
      have h3 := dir_mono T H (i := i-1) (j := i) (by omega) (by omega) (by omega)
      have h5 := w_nonneg T H (i := i) (by omega) (by omega)
      rw [h] at h3; linarith
    obtain ⟨x, ⟨h4, -⟩, h5⟩ := ((loCdf_left X (t i)).and (Ioo_mem_nhdsLT l0)).exists
    have h6 := T.lin (i-1) (by omega) x ⟨h5.1.le, by rw [show i-1+1 = i by omega]; exact h5.2.le⟩
    have h6' := step T (i := i-1) (by omega)
    rw [show i-1+1 = i by omega] at h6'
    have h7 := T.low x ⟨hi0.1.trans h5.1.le, h5.2.le.trans hi1.2⟩
    have h8 := loCdf_le_upCdf X x
    rw [← h4]
    nlinarith [mul_pos h3 (sub_pos.mpr h5.2)]

/-- **The inner pieces of a stretch give a run.** -/
theorem stretch_run (hX : Function.Injective X) {c K : ℕ} (h1 : a + 2 ≤ c) (h2 : c + K + 1 ≤ b)
    (hu : u ≤ t c) (hv : t (c+K) ≤ v) : RunIn (dir w a) K u v X := by
  have hm := H.lt_m
  refine Chain.runIn (h := wall X (dir w a)) (e := if dir w a = 1 then 0 else 1)
    (τ := fun j => t (c+j)) (c := fun j => w (c+j)) ⟨dir_or w a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hX ?_
  · intro x hx
    rcases dir_or w a with h | h <;> rw [h]
    · rw [wall_one, ite_eq_left rfl]; exact loCdf_rank X x
    · rw [wall_neg, ite_eq_right (by norm_num)]; exact upCdf_rank hX hx
  · intro j hj; exact knot_obs T H (by omega) (by omega)
  · intro j hj; exact T.lt _ (by omega)
  · intro j hj; exact wall_step T H (i := c+j) (by omega) (by omega)
  · intro j hj x hx
    have h3 := T.lin (c+j) (by omega) x hx
    have h4 := touch T H (i := c+j) (by omega) (by omega)
    have h5 := wall_side T (dir_or w a) (x := x) ⟨(knot_mem T (i := c+j) (by omega)).1.trans hx.1,
      hx.2.trans (knot_mem T (i := c+j+1) (by omega)).2⟩
    have h6 := dir_sq w a
    have e1 : wall X (dir w a) x - wall X (dir w a) (t (c+j)) - w (c+j) * (x - t (c+j)) =
        wall X (dir w a) x - S x + dir w a * ε := by linarith
    rw [e1]
    have : dir w a * (wall X (dir w a) x - S x + dir w a * ε) =
        dir w a * (wall X (dir w a) x - S x) + (dir w a * dir w a) * ε := by ring
    rw [this, h6]; linarith
  · intro j hj; exact w_pos T H (by omega) (by omega)
  · intro i hi j hj; exact dir_mono T H (by omega) (by omega) (by omega)
  · intro j hj
    exact ⟨hu.trans (T.mono (Nat.le_add_right c j)), (T.mono (Nat.add_le_add_left hj c)).trans hv⟩

/-- An interval with K+1 knots has more than K observations. -/
theorem stretch_cnt {c K : ℕ} (h1 : a + 2 ≤ c) (h2 : c + K + 1 ≤ b)
    (hu : u ≤ t c) (hv : t (c+K) ≤ v) : (K:ℝ) ≤ cnt X u v := by
  classical
  have hm := H.lt_m
  have h3 (j : Fin (K+1)) : ∃ l, X l = t (c+j) := knot_obs T H (by omega) (by omega)
  choose l hl using h3
  have hinj : Function.Injective l := by
    intro i j hij
    have h4 : t (c+i) = t (c+j) := by rw [← hl, ← hl, hij]
    by_contra hne
    have key : ∀ i j : Fin (K+1), i.val < j.val → t (c+i) < t (c+j) := fun i j hlt =>
      (T.lt (c+i) (by omega)).trans_le (T.mono (by omega))
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact (key i j h).ne h4
    · exact (key j i h).ne' h4
  have h5 : (Finset.univ.map ⟨l, hinj⟩).card = K+1 := by simp
  have h6 : (((Finset.univ.map ⟨l, hinj⟩).card : ℕ) : ℝ) ≤ cnt X u v := by
    unfold cnt
    rw [Finset.card_eq_sum_ones]; push_cast
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun i _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    have h7 : X (l j) ∈ Icc u v := by
      rw [hl]
      exact ⟨hu.trans (T.mono (Nat.le_add_right c j)),
        (T.mono (Nat.add_le_add_left (Nat.lt_succ_iff.mp j.2) c)).trans hv⟩
    change (1:ℝ) ≤ (Icc u v).indicator (fun _ => (1:ℝ)) (X (l j))
    rw [indicator_of_mem h7]
  rw [h5] at h6; push_cast at h6; linarith

/-- **The masses of the two extreme pieces.** -/
theorem stretch_ends (hε : 0 ≤ ε) (h1 : gapErr f X (t a) (t (a+1)) ≤ e)
    (h2 : gapErr f X (t b) (t (b+1)) ≤ e) :
    dir w a * (prim f (t (a+1)) - prim f (t a)) ≤ dir w a * (w a * (t (a+1) - t a)) - ε + e ∧
    dir w a * (w b * (t (b+1) - t b)) + ε - e ≤ dir w a * (prim f (t (b+1)) - prim f (t b)) := by
  have hm := H.lt_m
  have hab := H.lt
  have sa := step T (i := a) (by omega)
  have sb := step T (i := b) hm
  have ta := touch T H (i := a+1) (by omega) (by omega)
  have tb := touch T H (i := b) hab le_rfl
  have da := dir_step T H (i := a) le_rfl hab
  have db := dir_step T H (i := b-1) (by omega) (by omega)
  rw [show b-1+1 = b by omega] at db
  have ca := (abs_le.mp (closed_le_gapErr.trans h1))
  have oa := (abs_le.mp (open_le_gapErr.trans h1))
  have cb := (abs_le.mp (closed_le_gapErr.trans h2))
  have ob := (abs_le.mp (open_le_gapErr.trans h2))
  -- the left end of a
  have la : (S (t a) = loCdf X (t a) ∧ S (t a) = upCdf X (t a)) ∨
      (w a < w (a-1) ∧ S (t a) = upCdf X (t a) - ε ∧ w a < w (a+1)) ∨
      (w (a-1) < w a ∧ S (t a) = loCdf X (t a) + ε ∧ w (a+1) < w a) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, T.zero]; exact .inl ⟨T.left.2, T.left.1⟩
    · right
      have h3 := T.turn (a-1) (by omega)
      have h4 := T.turn a (by omega)
      rw [show a-1+1 = a by omega] at h3
      rcases H.left with h5 | h5 | h5
      · omega
      · omega
      · rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
        · exact absurd (iff_of_true h3.1 h4.1) h5
        · exact .inr ⟨h3.1, h3.2, h4.1⟩
        · exact .inl ⟨h3.1, h3.2, h4.1⟩
        · exact absurd (iff_of_false h3.1.not_gt h4.1.not_gt) h5
  have rb : (S (t (b+1)) = loCdf X (t (b+1)) ∧ S (t (b+1)) = upCdf X (t (b+1))) ∨
      (w b < w (b+1) ∧ S (t (b+1)) = loCdf X (t (b+1)) + ε ∧ w b < w (b-1)) ∨
      (w (b+1) < w b ∧ S (t (b+1)) = upCdf X (t (b+1)) - ε ∧ w (b-1) < w b) := by
    by_cases h0 : b+1 = m
    · rw [h0, T.one]; exact .inl ⟨T.right.2, T.right.1⟩
    · right
      have h3 := T.turn (b-1) (by omega)
      have h4 := T.turn b (by omega)
      rw [show b-1+1 = b by omega] at h3
      rcases H.right with h5 | h5 | h5
      · omega
      · omega
      · rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
        · exact absurd (iff_of_true h3.1 h4.1) h5
        · exact .inr ⟨h4.1, h4.2, h3.1⟩
        · exact .inl ⟨h4.1, h4.2, h3.1⟩
        · exact absurd (iff_of_false h3.1.not_gt h4.1.not_gt) h5
  rcases dir_or w a with hd | hd <;> rw [hd] at ta tb da db ⊢
  · rw [wall_one] at ta tb
    constructor
    · rcases la with la | la | la
      · linarith [la.1, la.2]
      · linarith [la.2.1]
      · linarith [la.2.2]
    · rcases rb with rb | rb | rb
      · linarith [rb.1, rb.2]
      · linarith [rb.2.2]
      · linarith [rb.2.1]
  · rw [wall_neg] at ta tb
    constructor
    · rcases la with la | la | la
      · linarith [la.1, la.2]
      · linarith [la.2.2]
      · linarith [la.2.1]
    · rcases rb with rb | rb | rb
      · linarith [rb.1, rb.2]
      · linarith [rb.2.1]
      · linarith [rb.2.2]

/-! ### The cuts -/

theorem lo_mem : t a ≤ lo t a ∧ lo t a < t (a+1) := by
  have h1 := T.lt a (by have := H.lt; have := H.lt_m; omega)
  unfold lo; split_ifs with h
  · rw [h] at h1 ⊢; rw [T.zero] at h1 ⊢; exact ⟨le_rfl, h1⟩
  · constructor <;> linarith

theorem hi_mem : t b < hi m t b ∧ hi m t b ≤ t (b+1) := by
  have h1 := T.lt b H.lt_m
  unfold hi; split_ifs with h
  · rw [h] at h1 ⊢; rw [T.one] at h1 ⊢; exact ⟨h1, le_rfl⟩
  · constructor <;> linarith

theorem cut_left : cut m t a b a = lo t a := by simp [cut]
theorem cut_right : cut m t a b (b+1) = hi m t b := by
  have := H.lt; rw [cut, ite_eq_right (by omega), ite_eq_left (by omega)]
theorem cut_mid (h1 : a < i) (h2 : i ≤ b) : cut m t a b i = t i := by
  rw [cut, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem cut_lt (h1 : a ≤ i) (h2 : i ≤ b) : cut m t a b i < cut m t a b (i+1) := by
  have hab := H.lt
  have hm := H.lt_m
  rcases h1.eq_or_lt with rfl | h1
  · rw [cut_left T H, cut_mid T H (by omega) (by omega)]; exact (lo_mem T H).2
  · rw [cut_mid T H h1 h2]
    rcases h2.eq_or_lt with rfl | h2
    · rw [cut_right T H]; exact (hi_mem T H).1
    · rw [cut_mid T H (by omega) (by omega)]; exact T.lt i (by omega)

theorem cut_mono (h1 : a ≤ i) (h2 : i ≤ j) (h3 : j ≤ b+1) :
    cut m t a b i ≤ cut m t a b j := by
  induction j, h2 using Nat.le_induction with
  | base => rfl
  | succ j h2 ih => exact (ih (by omega)).trans (cut_lt T H (by omega) (by omega)).le

/-- A part is in its piece. -/
theorem cut_piece (h1 : a ≤ i) (h2 : i ≤ b) :
    t i ≤ cut m t a b i ∧ cut m t a b (i+1) ≤ t (i+1) := by
  have hab := H.lt
  constructor
  · rcases h1.eq_or_lt with rfl | h1
    · rw [cut_left T H]; exact (lo_mem T H).1
    · rw [cut_mid T H h1 h2]
  · rcases h2.eq_or_lt with rfl | h2
    · rw [cut_right T H]; exact (hi_mem T H).2
    · rw [cut_mid T H (by omega) (by omega)]

/-- The hull is at most twice as long as the stretch. -/
theorem hull_le : t (b+1) - t a ≤ 2 * (hi m t b - lo t a) ∧ t a ≤ lo t a ∧ hi m t b ≤ t (b+1) := by
  refine ⟨?_, (lo_mem T H).1, (hi_mem T H).2⟩
  have hab := H.lt
  have h1 : lo t a ≤ (t a + t (a+1))/2 := by
    have := T.lt a (by have := H.lt_m; omega)
    unfold lo; split_ifs with h
    · rw [h] at this ⊢; rw [T.zero] at this ⊢; linarith
    · rfl
  have h2 : (t b + t (b+1))/2 ≤ hi m t b := by
    have := T.lt b H.lt_m
    unfold hi; split_ifs with h
    · rw [h] at this ⊢; rw [T.one] at this ⊢; linarith
    · rfl
  have h3 : t (a+1) ≤ t b := T.mono (by omega)
  linarith

end taut

/-! ### Each point is in one part -/

/-- If there are two pieces, each point is in a part of a stretch. -/
theorem exists_part (T : Taut (upCdf X) (loCdf X) S ε m t w) (hm : 2 ≤ m) (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ a b j, Stretch m w a b ∧ a ≤ j ∧ j ≤ b ∧ x ∈ Ico (cut m t a b j) (cut m t a b (j+1)) := by
  classical
  let P (a : ℕ) : Prop := Ext m w a ∧ lo t a ≤ x
  have hP0 : P 0 := ⟨.inl rfl, by simp only [lo, ite_true]; exact hx.1⟩
  let a := Nat.findGreatest P (m-2)
  have ha : P a := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have ham : a ≤ m-2 := Nat.findGreatest_le _
  have hmax (c : ℕ) (h1 : a < c) (h2 : c ≤ m-2) : ¬ P c := Nat.findGreatest_is_greatest h1 h2
  have hex : ∃ b, a < b ∧ Ext m w b := ⟨m-1, by omega, .inr (.inl (by omega))⟩
  let b := Nat.find hex
  obtain ⟨hab, hb⟩ := Nat.find_spec hex
  have hbm : b ≤ m-1 := Nat.find_min' hex ⟨by omega, .inr (.inl (by omega))⟩
  have H : Stretch m w a b := ⟨hab, by omega, ha.1, hb, fun c h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
  have hxb : x < hi m t b := by
    unfold hi; split_ifs with h
    · exact hx.2
    · have h1 := hmax b hab (by omega)
      by_contra! h2
      refine h1 ⟨hb, ?_⟩
      rw [lo, ite_eq_right (by omega)]; exact h2
  let Q (j : ℕ) : Prop := a ≤ j ∧ cut m t a b j ≤ x
  have hQ : Q a := ⟨le_rfl, by rw [cut_left T H]; exact ha.2⟩
  let j := Nat.findGreatest Q b
  have hj : Q j := Nat.findGreatest_spec hab.le hQ
  have hjb : j ≤ b := Nat.findGreatest_le _
  refine ⟨a, b, j, H, hj.1, hjb, hj.2, ?_⟩
  by_contra! h1
  rcases hjb.eq_or_lt with h2 | h2
  · rw [h2, cut_right T H] at h1; linarith
  · exact Nat.findGreatest_is_greatest (show j < j+1 by omega) (by omega) ⟨by omega, h1⟩

theorem part_unique (T : Taut (upCdf X) (loCdf X) S ε m t w) {a' b' j' : ℕ} (H : Stretch m w a b)
    (H' : Stretch m w a' b') (h1 : a ≤ j ∧ j ≤ b) (h1' : a' ≤ j' ∧ j' ≤ b')
    (hx : x ∈ Ico (cut m t a b j) (cut m t a b (j+1)))
    (hx' : x ∈ Ico (cut m t a' b' j') (cut m t a' b' (j'+1))) : a' = a ∧ b' = b ∧ j' = j := by
  have key : ∀ {a b j a' b' j' : ℕ}, Stretch m w a b → Stretch m w a' b' → a ≤ j ∧ j ≤ b →
      a' ≤ j' ∧ j' ≤ b' → x ∈ Ico (cut m t a b j) (cut m t a b (j+1)) →
      x ∈ Ico (cut m t a' b' j') (cut m t a' b' (j'+1)) → ¬ a < a' := by
    intro a b j a' b' j' H H' h1 h1' hx hx' hlt
    have h2 : b ≤ a' := by
      by_contra! h; exact H.inner a' hlt h H'.left
    have h3 : x < hi m t b := hx.2.trans_le (by
      rw [← cut_right T H]; exact cut_mono T H (by omega) (by omega) le_rfl)
    have h4 : lo t a' ≤ x := le_trans (by
      rw [← cut_left T H']; exact cut_mono T H' le_rfl h1'.1 (by omega)) hx'.1
    have h5 := (hi_mem T H).2
    have h6 := (lo_mem T H').1
    have := H'.lt; have := H'.lt_m; have := H.lt
    rcases h2.eq_or_lt with rfl | h2
    · rw [hi, ite_eq_right (by omega)] at h3
      rw [lo, ite_eq_right (by omega)] at h4
      linarith
    · have : t (b+1) ≤ t a' := T.mono (by omega)
      linarith
  have e1 : a' = a := le_antisymm (not_lt.mp (key H H' h1 h1' hx hx'))
    (not_lt.mp (key H' H h1' h1 hx' hx))
  subst e1
  have e2 : b' = b := by
    rcases lt_trichotomy b' b with h | h | h
    · exact absurd H'.right (H.inner b' H'.lt h)
    · exact h
    · exact absurd H.right (H'.inner b H.lt h)
  subst e2
  refine ⟨rfl, rfl, ?_⟩
  rcases lt_trichotomy j' j with h | h | h
  · have := cut_mono T H (i := j'+1) (j := j) (by omega) (by omega) (by omega)
    linarith [hx.1, hx'.2]
  · exact h
  · have := cut_mono T H (i := j+1) (j := j') (by omega) (by omega) (by omega)
    linarith [hx.2, hx'.1]

theorem stringSlope_eq (T : Taut (upCdf X) (loCdf X) S ε m t w) (H : Stretch m w a b)
    (h1 : a ≤ j ∧ j ≤ b) (hx : x ∈ Ico (cut m t a b j) (cut m t a b (j+1))) :
    stringSlope X k z m t w x =
      signed X (dir w a) z (cut m t a b (winL k a b j)) (cut m t a b (winR k a b j)) := by
  have hb := H.lt_m
  have hab := H.lt
  unfold stringSlope
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega)),
    Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr (by omega)),
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),
    ite_eq_left ⟨H, h1.1, h1.2, hx⟩]
  · intro j' _ hj'
    exact ite_eq_right fun h => hj' (part_unique T H h.1 h1 ⟨h.2.1, h.2.2.1⟩ hx h.2.2.2).2.2
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun j' _ => ?_
    exact ite_eq_right fun h => hb' (part_unique T H h.1 h1 ⟨h.2.1, h.2.2.1⟩ hx h.2.2.2).2.1
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun j' _ => ?_
    exact ite_eq_right fun h => ha' (part_unique T H h.1 h1 ⟨h.2.1, h.2.2.1⟩ hx h.2.2.2).1

theorem stringSlope_one (T : m < 2) : stringSlope X k z m t w x = 0 := by
  unfold stringSlope
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun j _ => ?_
  refine ite_eq_right fun h => ?_
  have := h.1.lt; have := h.1.lt_m; omega

theorem stringSlope_memLp (X : Fin n → ℝ) (k : ℕ) (z : ℝ) (m : ℕ) (t w : ℕ → ℝ) :
    MemLp (stringSlope X k z m t w) 2 unitVol := by
  classical
  have hfm : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  unfold stringSlope
  refine memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ => memLp_finsetSum _ fun j _ => ?_
  by_cases h : Stretch m w a b ∧ a ≤ j ∧ j ≤ b
  · have e : (fun x => if Stretch m w a b ∧ a ≤ j ∧ j ≤ b ∧
        x ∈ Ico (cut m t a b j) (cut m t a b (j+1)) then signed X (dir w a) z
          (cut m t a b (winL k a b j)) (cut m t a b (winR k a b j)) else 0) =
        (Ico (cut m t a b j) (cut m t a b (j+1))).indicator fun _ => signed X (dir w a) z
          (cut m t a b (winL k a b j)) (cut m t a b (winR k a b j)) := by
      funext x; simp [indicator_apply, h.1, h.2.1, h.2.2]
    exact e ▸ (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet
  · have e : (fun x => if Stretch m w a b ∧ a ≤ j ∧ j ≤ b ∧
        x ∈ Ico (cut m t a b j) (cut m t a b (j+1)) then signed X (dir w a) z
          (cut m t a b (winL k a b j)) (cut m t a b (winR k a b j)) else 0) = fun _ => 0 := by
      funext x; exact ite_eq_right fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    exact e ▸ memLp_const 0

end OracleCount.StringSlope
