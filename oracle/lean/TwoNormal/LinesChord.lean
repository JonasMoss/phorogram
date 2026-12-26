module

public import TameBins.FlatNear
import Mathlib.Tactic

/-!
# The chords of best cores near an interval with a constant mean

The lemmas of `TameBins.FlatEnds` for a domain with a hole. In `[α,β]` the density has the mean `c`
between any two places of the domain, so a bump of integral 0 may lie in the hole.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Lines
open TameBins TameBins.FlatPiece
open FreeCuts (Knot below upto loss)
open FreeCuts.Notch (Rel chain_iff)
open Gap (IsCore IsBest knots knots_mono)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s u v m : List Knot}
  {p q a b z : Knot} {α β c e : ℝ}

/-- Between places of `D` in `[α,β]` the mean of `f` is `c`. The two ends are in `D` and are not
observations. This is `FlatPiece.Setup` without the condition that all of `[α,β]` is in `D`. -/
structure Even (f : ℝ → ℝ) (n : ℕ) (D : Set ℝ) (X : Fin n → ℝ) (α β c : ℝ) : Prop where
  lt : α < β
  mean : ∀ x ∈ D, ∀ y ∈ D, α ≤ x → x < y → y ≤ β → ∫ t in x..y, f t = c * (y - x)
  left : upto X α = below X α
  right : upto X β = below X β
  memα : α ∈ D
  memβ : β ∈ D

theorem Even.ph (h : Even f n D X α β c) (hp : p.1 ∈ D) (hq : q.1 ∈ D) (h1 : α ≤ p.1)
    (h2 : p.1 < q.1) (h3 : q.1 ≤ β) : FlatPiece.ph f n p q = n * c := by
  have g := (sub_pos.2 h2).ne'
  rw [FlatPiece.ph, FreeCuts.mean, h.mean _ hp _ hq h1 h2 h3]; field_simp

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
  rw [hS.ph hS.memα hz.1 le_rfl h1 h2] at k2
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
  rw [hS.ph hz.1 hS.memβ h1 h2 le_rfl] at k2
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
  have hm := hS.ph (hk p (by simp)).1 (hk q (by simp)).1 h1 hpq h2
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

end TwoNormal.Lines
