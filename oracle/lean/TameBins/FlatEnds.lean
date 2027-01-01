module

public import TameBins.FlatChord
import Mathlib.Tactic

/-!
# The chord function near the ends of a flat interval

`f` has the mean `c` between any two places of `D` in `[α,β]` (`Even`), for instance because `f = c`
on `[α,β]` almost everywhere (`Setup`). A best core has a chord at `α`, and `wgt` measures how much the
data deviate from their means in the bin that contains `α` (Lemma 4 of `flat-rayleigh.md`). If this is
at most `e` at both ends, then the chord function is within `4e` of the line through the numbers of
observations at `α` and `β` (`knot_near`, `line_near`, `bin_near`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto loss binLoss height mean)
open FreeCuts.Notch (Rel chain_iff)
open Gap (IsCore IsBest knots knots_mono)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s u v m : List Knot}
  {p q a b z : Knot} {α β c e : ℝ}

/-! ## The deviation -/

/-- The count of a bin minus its mean. -/
def dv (f : ℝ → ℝ) (n : ℕ) (p q : Knot) : ℝ := (q.2 : ℝ) - p.2 - n * ∫ x in p.1..q.1, f x

/-- The weighted deviation in the bin around `z`. The end of the bin that is farther away has the
smaller weight. -/
def wgt (f : ℝ → ℝ) (n : ℕ) (u : List Knot) (z : Knot) (v : List Knot) : ℝ :=
  match u.getLast?, v.head? with
  | some a, some b => ((b.1 - z.1) * |dv f n a z| + (z.1 - a.1) * |dv f n z b|) / (b.1 - a.1)
  | some a, none => |dv f n a z|
  | none, some b => |dv f n z b|
  | none, none => 0

theorem sl_ph (h : p.1 < q.1) : (q.1 - p.1) * (sl p q - ph f n p q) = dv f n p q := by
  have := (sub_pos.2 h).ne'
  unfold sl ph mean dv; field_simp

/-- **The chord near a place in a bin.** `b` is the right end of the bin. -/
theorem cut_right (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X (u ++ b :: v))
    (hz : z ∈ knots D X) (h1 : ∀ a ∈ u, a.1 < z.1) (h2 : z.1 < b.1) (hu : u = [] → ¬ BddBelow D)
    (hw : wgt f n u z (b :: v) ≤ e) :
    |(z.2 : ℝ) - (b.2 - lsl u b * (b.1 - z.1))| ≤ 2 * e ∧
      (b.1 - z.1) * |lph f n u b - ph f n z b| ≤ e := by
  have hb : ∀ x ∈ b :: v, z.1 < x.1 := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2
    · have := (List.pairwise_cons.1 (List.pairwise_append.1 (core_iff.1 h.1).2.1).2.1).1 x hx
      exact h2.trans this.1
  have h3 := cut hf hn h hz h1 hb hu (by simp)
  have g2 := sub_pos.2 h2
  have e2 := sl_ph (f := f) (n := n) h2
  rw [rsl_cons, rph_cons] at h3
  have e0 : (z.2 : ℝ) - b.2 = -((b.1 - z.1) * sl z b) := by unfold sl; field_simp; ring
  rcases snoc_cases u with rfl | ⟨u, a, rfl⟩
  · simp only [lph_nil, lsl_nil, wgt, List.getLast?_nil, List.head?_cons] at *
    have h4 : (b.1 - z.1) * |0 - ph f n z b| ≤ e := by
      refine le_trans ?_ hw
      rw [← e2, abs_mul, abs_of_pos g2]
      refine mul_le_mul_of_nonneg_left (h3.trans_eq ?_) g2.le
      rw [← abs_neg]; congr 1; ring
    refine ⟨?_, h4⟩
    have h5 : (z.2 : ℝ) - (b.2 - 0 * (b.1 - z.1)) =
        -((b.1 - z.1) * (sl z b - ph f n z b)) + (b.1 - z.1) * (0 - ph f n z b) := by linarith
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, e2, abs_mul, abs_of_pos g2]; linarith
  · have h1 := h1 a (by simp)
    have g1 := sub_pos.2 h1
    have g3 := sub_pos.2 (h1.trans h2)
    have e1 := sl_ph (f := f) (n := n) h1
    simp only [lph_concat, lsl_concat, wgt, List.getLast?_concat, List.head?_cons] at *
    set K := sl a z - sl z b with hK
    set M := ph f n a z - ph f n z b with hM
    set t := (z.1 - a.1) * (b.1 - z.1) / (b.1 - a.1) with ht
    have ht0 : 0 < t := by positivity
    have h5 : t * |K - M| ≤ e := by
      refine le_trans ?_ hw
      have h6 : t * (K - M) =
          ((b.1 - z.1) * dv f n a z - (z.1 - a.1) * dv f n z b) / (b.1 - a.1) := by
        rw [← e1, ← e2, ht, hK, hM]; field_simp; ring
      rw [← abs_of_pos ht0, ← abs_mul, h6, abs_div, abs_of_pos g3]
      gcongr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos g1, abs_of_pos g2]
    have h7 : t * |M| ≤ e := by
      refine (mul_le_mul_of_nonneg_left (h3.trans_eq ?_) ht0.le).trans h5
      congr 1; rw [hK, hM]; ring
    have s1 := sl_add h1 h2
    have s2 := ph_add (n := n) hf h1 h2
    constructor
    · have h8 : (z.2 : ℝ) - (b.2 - sl a b * (b.1 - z.1)) = t * K := by
        have : sl a b = ((z.1 - a.1) * sl a z + (b.1 - z.1) * sl z b) / (b.1 - a.1) := by
          rw [← s1]; field_simp
        rw [this, show (z.2 : ℝ) = b.2 - (b.1 - z.1) * sl z b by linarith, ht, hK]
        field_simp; ring
      rw [h8, show t * K = t * (K - M) + t * M by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos ht0]; linarith
    · have h8 : (b.1 - z.1) * (ph f n a b - ph f n z b) = t * M := by
        have : ph f n a b = ((z.1 - a.1) * ph f n a z + (b.1 - z.1) * ph f n z b) / (b.1 - a.1) := by
          rw [← s2]; field_simp
        rw [this, ht, hM]; field_simp; ring
      rw [← abs_of_pos g2, ← abs_mul, h8, abs_mul, abs_of_pos ht0]; exact h7

/-- The same with the left end `a` of the bin. -/
theorem cut_left (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X (u ++ a :: v))
    (hz : z ∈ knots D X) (h1 : a.1 < z.1) (h2 : ∀ b ∈ v, z.1 < b.1) (hv : v = [] → ¬ BddAbove D)
    (hw : wgt f n (u ++ [a]) z v ≤ e) :
    |(z.2 : ℝ) - (a.2 + rsl a v * (z.1 - a.1))| ≤ 2 * e ∧
      (z.1 - a.1) * |rph f n a v - ph f n a z| ≤ e := by
  have g1 := sub_pos.2 h1
  have e1 := sl_ph (f := f) (n := n) h1
  have e0 : (z.2 : ℝ) - a.2 = (z.1 - a.1) * sl a z := by unfold sl; field_simp
  cases v with
  | nil =>
    have hb : ∀ x ∈ u ++ [a], x.1 < z.1 := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ((List.pairwise_append.1 (core_iff.1 h.1).2.1).2.2 x hx a (by simp)).1.trans h1
      · rw [List.mem_singleton.1 hx]; exact h1
    have h3 := cut hf hn (u := u ++ [a]) (v := []) (by simpa using h) hz hb h2 (by simp) hv
    simp only [lph_concat, lsl_concat, rsl_nil, rph_nil, wgt, List.getLast?_concat,
      List.head?_nil] at *
    have h4 : (z.1 - a.1) * |0 - ph f n a z| ≤ e := by
      refine le_trans ?_ hw
      rw [← e1, abs_mul, abs_of_pos g1]
      refine mul_le_mul_of_nonneg_left ?_ g1.le
      rw [abs_sub_comm]
      exact h3.trans_eq (by congr 1; ring)
    refine ⟨?_, h4⟩
    rw [show (z.2 : ℝ) - (a.2 + 0 * (z.1 - a.1)) =
        (z.1 - a.1) * (sl a z - ph f n a z) - (z.1 - a.1) * (0 - ph f n a z) by linarith]
    refine (abs_sub _ _).trans ?_
    rw [e1, abs_mul (z.1 - a.1), abs_of_pos g1]; linarith
  | cons b v =>
    have h2 := h2 b (by simp)
    have hb : ∀ x ∈ u ++ [a], x.1 < z.1 := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ((List.pairwise_append.1 (core_iff.1 h.1).2.1).2.2 x hx a (by simp)).1.trans h1
      · rw [List.mem_singleton.1 hx]; exact h1
    obtain ⟨k1, k2⟩ := cut_right hf hn (u := u ++ [a]) (b := b) (v := v) (by simpa using h) hz hb h2
      (by simp) hw
    have g2 := sub_pos.2 h2
    have g3 := sub_pos.2 (h1.trans h2)
    simp only [lsl_concat, lph_concat, rsl_cons, rph_cons] at *
    constructor
    · have : (a.2 : ℝ) + sl a b * (z.1 - a.1) = b.2 - sl a b * (b.1 - z.1) := by
        unfold sl; field_simp; ring
      rw [this]; exact k1
    · have s2 := ph_add (n := n) hf h1 h2
      have : (z.1 - a.1) * (ph f n a b - ph f n a z) =
          -((b.1 - z.1) * (ph f n a b - ph f n z b)) := by linarith
      rw [← abs_of_pos g1, ← abs_mul, this, abs_neg, abs_mul, abs_of_pos g2]; exact k2

/-! ## A flat interval -/

/-- `f = c` on the interval, and the two places are not observations. -/
structure Setup (f : ℝ → ℝ) (n : ℕ) (D : Set ℝ) (X : Fin n → ℝ) (α β c : ℝ) : Prop where
  lt : α < β
  const : ∀ᵐ x, x ∈ Ioo α β → f x = c
  left : upto X α = below X α
  right : upto X β = below X β
  sub : Icc α β ⊆ D

/-- The place `x` with the observations to the left of it. -/
def at' (X : Fin n → ℝ) (x : ℝ) : Knot := (x, below X x)

theorem at_mem {x : ℝ} (hx : x ∈ D) : at' X x ∈ knots D X :=
  ⟨hx, le_rfl, FreeCuts.below_le_upto X x⟩

/-- The first and the last knot are the ends of `D`, if it has ends. -/
structure Padded (D : Set ℝ) (s : List Knot) : Prop where
  low : BddBelow D → ∀ x ∈ D, ∃ p ∈ s, p.1 ≤ x
  high : BddAbove D → ∀ x ∈ D, ∃ p ∈ s, x ≤ p.1

/-- The deviation at the place `x` is at most `e` for the core `s`. -/
def Small (f : ℝ → ℝ) (X : Fin n → ℝ) (s : List Knot) (x e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ u v, s = u ++ v → (∀ a ∈ u, a.1 < x) → (∀ b ∈ v, x < b.1) → wgt f n u (at' X x) v ≤ e

/-- Between places of `D` in `[α,β]` the mean of `f` is `c`. The two ends are in `D` and are not
observations. So `D` may have a hole in `[α,β]`, with
a bump of integral 0 in it. -/
structure Even (f : ℝ → ℝ) (n : ℕ) (D : Set ℝ) (X : Fin n → ℝ) (α β c : ℝ) : Prop where
  lt : α < β
  mean : ∀ x ∈ D, ∀ y ∈ D, α ≤ x → x < y → y ≤ β → ∫ t in x..y, f t = c * (y - x)
  left : upto X α = below X α
  right : upto X β = below X β
  memα : α ∈ D
  memβ : β ∈ D

theorem Setup.even (h : Setup f n D X α β c) : Even f n D X α β c where
  lt := h.lt
  mean x _ y _ h1 h2 h3 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => c)]
    · simp [mul_comm]
    · filter_upwards [h.const, Measure.ae_ne volume β] with t ht hb htI
      rw [uIoc_of_le h2.le] at htI
      exact ht ⟨h1.trans_lt htI.1, lt_of_le_of_ne (htI.2.trans h3) hb⟩
  left := h.left
  right := h.right
  memα := h.sub ⟨le_rfl, h.lt.le⟩
  memβ := h.sub ⟨h.lt.le, le_rfl⟩

theorem Even.mean_eq (h : Even f n D X α β c) (hp : p.1 ∈ D) (hq : q.1 ∈ D) (h1 : α ≤ p.1)
    (h2 : p.1 < q.1) (h3 : q.1 ≤ β) : ph f n p q = n * c := by
  have g := (sub_pos.2 h2).ne'
  rw [ph, FreeCuts.mean, h.mean _ hp _ hq h1 h2 h3]; field_simp

theorem Even.eq_left (h : Even f n D X α β c) (hz : z ∈ knots D X) (e : z.1 = α) :
    z = at' X α := by
  obtain ⟨-, h1, h2⟩ := hz
  rw [e] at h1 h2; rw [h.left] at h2
  exact Prod.ext e (le_antisymm h2 h1)

theorem Even.eq_right (h : Even f n D X α β c) (hz : z ∈ knots D X) (e : z.1 = β) :
    z = at' X β := by
  obtain ⟨-, h1, h2⟩ := hz
  rw [e] at h1 h2; rw [h.right] at h2
  exact Prod.ext e (le_antisymm h2 h1)

/-- The bin to the left of the first knot in the interval. -/
theorem left_side (hf : Integrable f) (hn : 0 < n) (hS : Even f n D X α β c)
    (h : IsBest f D X (u ++ z :: v)) (hP : Padded D (u ++ z :: v)) (hu : ∀ a ∈ u, a.1 < α)
    (h1 : α ≤ z.1) (h2 : z.1 ≤ β) (hs : Small f X (u ++ z :: v) α e) :
    |(below X α : ℝ) - (z.2 - lsl u z * (z.1 - α))| ≤ 2 * e ∧
      (z.1 - α) * |lph f n u z - n * c| ≤ e ∧ (α < z.1 → u = [] → ¬ BddBelow D) := by
  have g := core_iff.1 h.1
  have hz := g.2.2.1 z (by simp)
  have e0 := hs.1
  rcases h1.eq_or_lt with h1 | h1
  · have := hS.eq_left hz h1.symm
    rw [this]; simp [at', e0]
  have hu' : u = [] → ¬ BddBelow D := by
    rintro rfl hb
    obtain ⟨p, hp, hpx⟩ := hP.low hb α hS.memα
    rcases List.mem_cons.1 hp with rfl | hp
    · linarith
    · have := (List.pairwise_cons.1 g.2.1).1 p hp
      linarith [this.1]
  have hb : ∀ b ∈ z :: v, α < b.1 := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · exact h1.trans ((List.pairwise_cons.1 (List.pairwise_append.1 g.2.1).2.1).1 b hb).1
  obtain ⟨k1, k2⟩ := cut_right hf hn h (at_mem (X := X) hS.memα) hu h1 hu'
    (hs.2 u _ rfl hu hb)
  rw [hS.mean_eq hS.memα hz.1 le_rfl h1 h2] at k2
  exact ⟨k1, k2, fun _ => hu'⟩

theorem right_side (hf : Integrable f) (hn : 0 < n) (hS : Even f n D X α β c)
    (h : IsBest f D X (u ++ z :: v)) (hP : Padded D (u ++ z :: v)) (hv : ∀ b ∈ v, β < b.1)
    (h1 : α ≤ z.1) (h2 : z.1 ≤ β) (hs : Small f X (u ++ z :: v) β e) :
    |(below X β : ℝ) - (z.2 + rsl z v * (β - z.1))| ≤ 2 * e ∧
      (β - z.1) * |rph f n z v - n * c| ≤ e ∧ (z.1 < β → v = [] → ¬ BddAbove D) := by
  have g := core_iff.1 h.1
  have hz := g.2.2.1 z (by simp)
  have e0 := hs.1
  have g1 := (List.pairwise_append.1 g.2.1).2.2
  rcases h2.eq_or_lt with h2 | h2
  · have := hS.eq_right hz h2
    rw [this]; simp [at', e0]
  have hv' : v = [] → ¬ BddAbove D := by
    rintro rfl hb
    obtain ⟨p, hp, hpx⟩ := hP.high hb β hS.memβ
    rcases List.mem_append.1 hp with hp | hp
    · linarith [(g1 p hp z (by simp)).1]
    · rw [List.mem_singleton.1 hp] at hpx; linarith
  have hb : ∀ b ∈ u ++ [z], b.1 < β := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact (g1 b hb z (by simp)).1.trans h2
    · rw [List.mem_singleton.1 hb]; exact h2
  obtain ⟨k1, k2⟩ := cut_left hf hn h (at_mem (X := X) hS.memβ) h2 hv hv'
    (hs.2 (u ++ [z]) v (by simp) hb hv)
  rw [hS.mean_eq hz.1 hS.memβ h1 h2 le_rfl] at k2
  exact ⟨k1, k2, fun _ => hv'⟩

/-- **The line through two neighbouring knots in the interval** is within `4e` of the data at both
ends. -/
theorem line_near (hf : Integrable f) (hn : 0 < n) (hS : Even f n D X α β c)
    (h : IsBest f D X (u ++ p :: q :: v)) (hP : Padded D (u ++ p :: q :: v))
    (hu : ∀ a ∈ u, a.1 < α) (hv : ∀ b ∈ v, β < b.1) (h1 : α ≤ p.1) (h2 : q.1 ≤ β)
    (ha : Small f X (u ++ p :: q :: v) α e) (hb : Small f X (u ++ p :: q :: v) β e) :
    |(below X α : ℝ) - (p.2 - sl p q * (p.1 - α))| ≤ 4 * e ∧
      |(below X β : ℝ) - (p.2 + sl p q * (β - p.1))| ≤ 4 * e := by
  have g := (core_iff.1 h.1).2.1
  have hpq : p.1 < q.1 :=
    ((List.pairwise_cons.1 (List.pairwise_append.1 g).2.1).1 q (by simp)).1
  have gq := sub_pos.2 hpq
  have hk := (core_iff.1 h.1).2.2.1
  have hm := hS.mean_eq (hk p (by simp)).1 (hk q (by simp)).1 h1 hpq h2
  have e0 := ha.1
  constructor
  · obtain ⟨k1, k2, k3⟩ := left_side hf hn hS h hP hu h1 (hpq.le.trans h2) ha
    rcases h1.eq_or_lt with h1 | h1
    · rw [← h1] at k1 ⊢; simp only [sub_self, mul_zero] at k1 ⊢; linarith
    have k4 := kink hf hn h (k3 h1) (by simp)
    rw [rsl_cons, rph_cons, hm] at k4
    have g1 := sub_pos.2 h1
    have : (below X α : ℝ) - (p.2 - sl p q * (p.1 - α)) = (below X α : ℝ) -
        (p.2 - lsl u p * (p.1 - α)) - (p.1 - α) * (lsl u p - sl p q) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos g1]
    have := mul_le_mul_of_nonneg_left k4 g1.le
    linarith
  · have h' : u ++ p :: q :: v = (u ++ [p]) ++ q :: v := by simp
    rw [h'] at h hP hb
    obtain ⟨k1, k2, k3⟩ := right_side hf hn hS h hP hv (h1.trans hpq.le) h2 hb
    have e1 : (p.2 : ℝ) + sl p q * (β - p.1) = q.2 + sl p q * (β - q.1) := by
      unfold sl; field_simp; ring
    rw [e1]
    rcases h2.eq_or_lt with h2 | h2
    · rw [h2] at k1 ⊢; simp only [sub_self, mul_zero] at k1 ⊢; linarith
    have k4 := kink hf hn h (by simp) (k3 h2)
    rw [lsl_concat, lph_concat, hm] at k4
    have g1 := sub_pos.2 h2
    have : (below X β : ℝ) - (q.2 + sl p q * (β - q.1)) = (below X β : ℝ) -
        (q.2 + rsl q v * (β - q.1)) - (β - q.1) * (sl p q - rsl q v) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos g1, abs_sub_comm (rph f n q v)] at *
    have := mul_le_mul_of_nonneg_left k4 g1.le
    linarith

/-- The line through the numbers of observations at the two ends. -/
def lam (X : Fin n → ℝ) (α β x : ℝ) : ℝ :=
  below X α + ((below X β : ℝ) - below X α) / (β - α) * (x - α)

theorem lam_left (X : Fin n → ℝ) (α β : ℝ) : lam X α β α = below X α := by simp [lam]

theorem lam_right (X : Fin n → ℝ) (h : α < β) : lam X α β β = below X β := by
  have := (sub_pos.2 h).ne'
  unfold lam; field_simp; ring

/-- A line that is close to `lam` at two places is close between them. -/
theorem lam_between {x y t d r : ℝ} (hx : |x - lam X α β p.1| ≤ e) (hy : |y - lam X α β q.1| ≤ e)
    (h : p.1 < q.1) (ht : t ∈ Icc p.1 q.1) (e1 : r = x + d * (t - p.1))
    (e2 : y = x + d * (q.1 - p.1)) : |r - lam X α β t| ≤ e := by
  have g := sub_pos.2 h
  have g1 := sub_nonneg.2 ht.1
  have g2 := sub_nonneg.2 ht.2
  have : (q.1 - p.1) * (r - lam X α β t) =
      (q.1 - t) * (x - lam X α β p.1) + (t - p.1) * (y - lam X α β q.1) := by
    rw [e1, e2]; unfold lam; ring
  rw [abs_le] at hx hy ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ g <;> nlinarith

/-- **A knot that is alone in the interval** is within `4e` of the line `lam`. -/
theorem knot_near (hf : Integrable f) (hn : 0 < n) (hS : Even f n D X α β c)
    (h : IsBest f D X (u ++ z :: v)) (hP : Padded D (u ++ z :: v))
    (hu : ∀ a ∈ u, a.1 < α) (hv : ∀ b ∈ v, β < b.1) (h1 : α ≤ z.1) (h2 : z.1 ≤ β)
    (ha : Small f X (u ++ z :: v) α e) (hb : Small f X (u ++ z :: v) β e) :
    |(z.2 : ℝ) - lam X α β z.1| ≤ 4 * e := by
  have e0 := ha.1
  have hz := (core_iff.1 h.1).2.2.1 z (by simp)
  obtain ⟨k1, k2, k3⟩ := left_side hf hn hS h hP hu h1 h2 ha
  obtain ⟨l1, l2, l3⟩ := right_side hf hn hS h hP hv h1 h2 hb
  rcases h1.eq_or_lt with h1 | h1
  · rw [hS.eq_left hz h1.symm]; simp [at', lam, e0]
  rcases h2.eq_or_lt with h2 | h2
  · rw [hS.eq_right hz h2]; simp [at', lam_right X hS.lt, e0]
  have k4 := kink hf hn h (k3 h1) (l3 h2)
  have g1 := sub_pos.2 h1
  have g2 := sub_pos.2 h2
  have g3 := sub_pos.2 hS.lt
  set A := (z.2 : ℝ) - lsl u z * (z.1 - α)
  set B := (z.2 : ℝ) + rsl z v * (β - z.1)
  have k5 : |lph f n u z - rph f n z v| ≤ |lph f n u z - n * c| + |rph f n z v - n * c| := by
    rw [show lph f n u z - rph f n z v = (lph f n u z - n * c) - (rph f n z v - n * c) by ring]
    exact abs_sub _ _
  have k6 : (z.1 - α) * (β - z.1) * |lsl u z - rsl z v| ≤ 2 * e * (β - α) := by
    calc _ ≤ (z.1 - α) * (β - z.1) * (2 * (|lph f n u z - n * c| + |rph f n z v - n * c|)) := by
          gcongr; exact k4.trans (by gcongr)
      _ = 2 * ((β - z.1) * ((z.1 - α) * |lph f n u z - n * c|) +
          (z.1 - α) * ((β - z.1) * |rph f n z v - n * c|)) := by ring
      _ ≤ 2 * ((β - z.1) * e + (z.1 - α) * e) := by gcongr
      _ = _ := by ring
  have k7 : (β - α) * ((z.2 : ℝ) - lam X α β z.1) =
      (β - z.1) * (A - below X α) + (z.1 - α) * (B - below X β) +
        (z.1 - α) * (β - z.1) * (lsl u z - rsl z v) := by
    simp only [A, B, lam]; field_simp; ring
  refine le_of_mul_le_mul_left ?_ g3
  rw [← abs_of_pos g3, ← abs_mul, k7, abs_of_pos g3]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul ((z.1 - α) * (β - z.1)), abs_of_pos g1, abs_of_pos g2,
    abs_of_pos (mul_pos g1 g2), abs_sub_comm A, abs_sub_comm B]
  nlinarith

end TameBins.FlatPiece
