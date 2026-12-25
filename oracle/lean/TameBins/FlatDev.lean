module

public import TameBins.FlatFew
import Mathlib.Tactic

/-!
# The deviation in the bins at the ends of a flat interval

If all count errors are at most `S`, then `Small s x (2S)` for every place `x` (`small_all`). If a
best core has a knot very close to `x`, and the count errors near `x` are at most `ω`, then the
deviation is `ω` plus a small part of `S` (`small_near`). There is a knot close to `x` if the
distribution function is not affine near `x` and `S` is much smaller than `n` (`exists_near`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open Gap (IsCore IsBest knots)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s u v : List Knot}
  {z : Knot} {x S ω ρ δ : ℝ}

/-- All count errors between places in `[lo,hi]` are at most `S`. -/
def Err (f : ℝ → ℝ) (n : ℕ) (D : Set ℝ) (X : Fin n → ℝ) (lo hi S : ℝ) : Prop :=
  ∀ z ∈ knots D X, ∀ z' ∈ knots D X, lo ≤ z.1 → z.1 < z'.1 → z'.1 ≤ hi → |dv f n z z'| ≤ S

/-- A bound for the weighted deviation from bounds for the two sides. -/
theorem wgt_le {E : ℝ} (h0 : 0 ≤ E) (hs : (u ++ v).Pairwise Rel) (hu : ∀ a ∈ u, a.1 < z.1)
    (hv : ∀ b ∈ v, z.1 < b.1)
    (h1 : ∀ a ∈ u, (∀ w ∈ u, w.1 ≤ a.1) → v = [] → |dv f n a z| ≤ E)
    (h2 : ∀ b ∈ v, (∀ w ∈ v, b.1 ≤ w.1) → u = [] → |dv f n z b| ≤ E)
    (h3 : ∀ a ∈ u, ∀ b ∈ v, (∀ w ∈ u, w.1 ≤ a.1) → (∀ w ∈ v, b.1 ≤ w.1) →
      (b.1 - z.1) * |dv f n a z| + (z.1 - a.1) * |dv f n z b| ≤ (b.1 - a.1) * E) :
    wgt f n u z v ≤ E := by
  obtain ⟨p1, p2, -⟩ := List.pairwise_append.1 hs
  have ha {u' : List Knot} {a : Knot} (e : u = u' ++ [a]) : ∀ w ∈ u, w.1 ≤ a.1 := by
    subst e
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact ((List.pairwise_append.1 p1).2.2 w hw a (by simp)).1.le
    · rw [List.mem_singleton.1 hw]
  have hb {v' : List Knot} {b : Knot} (e : v = b :: v') : ∀ w ∈ v, b.1 ≤ w.1 := by
    subst e
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact le_rfl
    · exact ((List.pairwise_cons.1 p2).1 w hw).1.le
  rcases snoc_cases u with rfl | ⟨u, a, rfl⟩ <;> cases v with
  | nil => ?_
  | cons b v => ?_
  · simpa [wgt] using h0
  · simpa [wgt] using h2 b (by simp) (hb rfl) rfl
  · simpa [wgt] using h1 a (by simp) (ha rfl) rfl
  · have k := h3 a (by simp) b (by simp) (ha rfl) (hb rfl)
    have g : 0 < b.1 - a.1 := by linarith [hu a (by simp), hv b (by simp)]
    simp only [wgt, List.getLast?_concat, List.head?_cons]
    rw [div_le_iff₀ g]; linarith

theorem small_all (hT : ∀ z ∈ knots D X, ∀ z' ∈ knots D X,
    z.1 < z'.1 → |dv f n z z'| ≤ S) (h0 : 0 ≤ S) (hx : x ∈ D) (h : IsBest f D X s) :
    Small f X s x S := by
  refine ⟨h0, fun u v e hu hv => ?_⟩
  subst e
  obtain ⟨-, h1, h2, -⟩ := core_iff.1 h.1
  have hz := at_mem (X := X) hx
  refine wgt_le h0 h1 hu hv (fun a ha _ _ => hT a (h2 a (by simp [ha])) _ hz (hu a ha))
    (fun b hb _ _ => hT _ hz b (h2 b (by simp [hb])) (hv b hb)) fun a ha b hb _ _ => ?_
  have k1 := hT a (h2 a (by simp [ha])) _ hz (hu a ha)
  have k2 := hT _ hz b (h2 b (by simp [hb])) (hv b hb)
  have g1 : 0 < x - a.1 := sub_pos.2 (hu a ha)
  have g2 : 0 < b.1 - x := sub_pos.2 (hv b hb)
  simp only [at'] at k1 k2 ⊢
  have := mul_le_mul_of_nonneg_left k1 g2.le
  have := mul_le_mul_of_nonneg_left k2 g1.le
  simp only [at'] at *
  linarith

/-- A knot close to `x` gives a small deviation. -/
theorem small_near (hS : Err f n D X (x - ρ) (x + ρ) ω) (hT : ∀ z ∈ knots D X, ∀ z' ∈ knots D X,
    z.1 < z'.1 → |dv f n z z'| ≤ S) (h0 : 0 ≤ S) (hω : 0 ≤ ω) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hx : x ∈ D) (h : IsBest f D X s) (hk : ∃ p ∈ s, |p.1 - x| ≤ ρ^2) :
    Small f X s x (ω + ρ*S) := by
  have hE : 0 ≤ ω + ρ*S := by positivity
  refine ⟨hE, fun u v e hu hv => ?_⟩
  subst e
  obtain ⟨-, h1, h2, -⟩ := core_iff.1 h.1
  have hz := at_mem (X := X) hx
  have hρ2 : ρ^2 ≤ ρ := by nlinarith
  have hle : ω ≤ ω + ρ*S := le_add_of_nonneg_right (by positivity)
  obtain ⟨p, hp, hpx⟩ := hk
  rw [abs_le] at hpx
  have la {a : Knot} (ha : a ∈ u) (h3 : x - a.1 ≤ ρ) : |dv f n a (at' X x)| ≤ ω :=
    hS a (h2 a (by simp [ha])) _ hz (by linarith) (hu a ha) (by simp only [at']; linarith)
  have lb {b : Knot} (hb : b ∈ v) (h3 : b.1 - x ≤ ρ) : |dv f n (at' X x) b| ≤ ω :=
    hS _ hz b (h2 b (by simp [hb])) (by simp only [at']; linarith) (hv b hb) (by linarith)
  refine wgt_le hE h1 hu hv (fun a ha hm hv0 => ?_) (fun b hb hm hu0 => ?_) fun a ha b hb hma hmb => ?_
  · subst hv0
    have := hm p (by simpa using hp)
    exact (la ha (by linarith)).trans hle
  · subst hu0
    have := hm p (by simpa using hp)
    exact (lb hb (by linarith)).trans hle
  have g1 : 0 < x - a.1 := sub_pos.2 (hu a ha)
  have g2 : 0 < b.1 - x := sub_pos.2 (hv b hb)
  have k1 := hT a (h2 a (by simp [ha])) _ hz (hu a ha)
  have k2 := hT _ hz b (h2 b (by simp [hb])) (hv b hb)
  have e1 : (at' X x).1 = x := rfl
  rw [e1]
  set A := |dv f n a (at' X x)|
  set B := |dv f n (at' X x) b|
  -- the far side has a small weight
  have far {g h A B : ℝ} (hg : 0 < g) (hh : 0 < h) (hgρ : g ≤ ρ^2) (hA : A ≤ ω) (hB : B ≤ S)
      (hB' : h ≤ ρ → B ≤ ω) : h*A + g*B ≤ (h + g)*(ω + ρ*S) := by
    rcases le_or_gt h ρ with h3 | h3
    · have := mul_le_mul_of_nonneg_left hA hh.le
      have := mul_le_mul_of_nonneg_left (hB' h3) hg.le
      have : 0 ≤ (h+g)*(ρ*S) := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_left hA hh.le
      have := mul_le_mul_of_nonneg_left hB hg.le
      have h4 : g ≤ (h+g)*ρ := by nlinarith
      have := mul_le_mul_of_nonneg_right h4 h0
      have : 0 ≤ g*ω := by positivity
      linarith
  rcases List.mem_append.1 hp with hp | hp
  · have h3 := hma p hp
    have := far g1 g2 (by linarith) (la ha (by linarith)) k2 (lb hb)
    rwa [show b.1 - x + (x - a.1) = b.1 - a.1 by ring] at this
  · have h3 := hmb p hp
    have := far g2 g1 (by linarith) (lb hb (by linarith)) k1 (la ha)
    rw [show x - a.1 + (b.1 - x) = b.1 - a.1 by ring] at this
    linarith

/-- Three places at which the distribution function is not affine. -/
structure Bend (f : ℝ → ℝ) (D : Set ℝ) (lo hi x₁ x₂ x₃ κ : ℝ) : Prop where
  lo : lo ≤ x₁
  lt₁ : x₁ < x₂
  lt₂ : x₂ < x₃
  hi : x₃ ≤ hi
  mem₁ : x₁ ∈ D
  mem₂ : x₂ ∈ D
  mem₃ : x₃ ∈ D
  bend : κ ≤ |(x₃ - x₁) * (∫ x in x₁..x₂, f x) - (x₂ - x₁) * ∫ x in x₁..x₃, f x|

/-- **There is a knot close to a place at which the distribution function bends.** -/
theorem exists_near (hf : Integrable f) (hn : 0 < n) {x₁ x₂ x₃ κ : ℝ}
    (hB : Bend f D (x - δ) (x + δ) x₁ x₂ x₃ κ) (hT : ∀ z ∈ knots D X, ∀ z' ∈ knots D X,
      z.1 < z'.1 → |dv f n z z'| ≤ S) (h0 : 0 ≤ S) (hκ : 10 * S * (x₃ - x₁) < n * κ)
    (h : IsBest f D X s) (hP : Padded D s) : ∃ p ∈ s, |p.1 - x| ≤ δ := by
  by_contra! hno
  have l1 := hB.lt₁; have l2 := hB.lt₂; have l0 := hB.lo; have l3 := hB.hi
  obtain ⟨u, m, v, rfl, g1, g2, g3⟩ := three_parts (x - δ) (x + δ) (core_iff.1 h.1).2.1
  have hm : m = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
    have := hno p (by simp [hp])
    exact absurd (abs_le.2 ⟨by linarith [(g2 p hp).1], by linarith [(g2 p hp).2]⟩) (not_le.2 this)
  subst hm
  rw [List.nil_append] at h hP
  -- the counts at the three places are near an affine function
  have key : ∃ A B : ℝ, ∀ y ∈ D, x - δ ≤ y → y ≤ x + δ → |(below X y : ℝ) - (A + B*y)| ≤ 2*S := by
    have hh (y : ℝ) (hy : y ∈ D) (y1 : x - δ ≤ y) (y2 : y ≤ x + δ) :
        wgt f n u (at' X y) v ≤ S :=
      (small_all hT h0 hy h).2 u v rfl
        (fun a ha => (g1 a ha).trans_le y1) fun b hb => y2.trans_lt (g3 b hb)
    cases v with
    | nil =>
      rcases snoc_cases u with rfl | ⟨u, a, rfl⟩
      · exact absurd rfl (core_iff.1 h.1).1
      rw [List.append_nil] at h hP
      refine ⟨a.2, 0, fun y hy y1 y2 => ?_⟩
      have hv : ([] : List Knot) = [] → ¬ BddAbove D := fun _ hB => by
        obtain ⟨p, hp, hpx⟩ := hP.high hB y hy
        linarith [g1 p hp]
      have := (cut_left hf hn h (at_mem (X := X) hy) ((g1 a (by simp)).trans_le y1) (by simp) hv
        (hh y hy y1 y2)).1
      simpa [at'] using this
    | cons b v =>
      refine ⟨b.2 - lsl u b * b.1, lsl u b, fun y hy y1 y2 => ?_⟩
      have hu : u = [] → ¬ BddBelow D := by
        rintro rfl hB
        obtain ⟨p, hp, hpx⟩ := hP.low hB y hy
        linarith [g3 p hp]
      have := (cut_right hf hn h (at_mem (X := X) hy) (fun a ha => (g1 a ha).trans_le y1)
        (y2.trans_lt (g3 b (by simp))) hu (hh y hy y1 y2)).1
      simp only [at'] at this
      convert this using 2; ring
  obtain ⟨A, B, key⟩ := key
  have k1 := abs_le.1 (key x₁ hB.mem₁ l0 (by linarith))
  have k2 := abs_le.1 (key x₂ hB.mem₂ (by linarith) (by linarith))
  have k3 := abs_le.1 (key x₃ hB.mem₃ (by linarith) l3)
  have d2 := abs_le.1 (hT _ (at_mem (X := X) hB.mem₁) _ (at_mem hB.mem₂) l1)
  have d3 := abs_le.1 (hT _ (at_mem (X := X) hB.mem₁) _ (at_mem hB.mem₃) (l1.trans l2))
  simp only [dv, at'] at d2 d3
  have hb := hB.bend
  set I₂ := ∫ x in x₁..x₂, f x
  set I₃ := ∫ x in x₁..x₃, f x
  have w1 : 0 < x₃ - x₁ := by linarith
  have w2 : 0 < x₂ - x₁ := by linarith
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have fin : n * |(x₃ - x₁) * I₂ - (x₂ - x₁) * I₃| ≤ 10 * S * (x₃ - x₁) := by
    rw [show (n:ℝ) * |(x₃ - x₁) * I₂ - (x₂ - x₁) * I₃| = |n * ((x₃ - x₁) * I₂ - (x₂ - x₁) * I₃)| by
      rw [abs_mul, abs_of_pos n0], abs_le]
    have m1 : (x₃-x₁)*(n*I₂) ≤ (x₃-x₁)*(B*(x₂-x₁) + 5*S) := by gcongr; linarith
    have m2 : (x₃-x₁)*(B*(x₂-x₁) - 5*S) ≤ (x₃-x₁)*(n*I₂) := by gcongr; linarith
    have m3 : (x₂-x₁)*(n*I₃) ≤ (x₂-x₁)*(B*(x₃-x₁) + 5*S) := by gcongr; linarith
    have m4 : (x₂-x₁)*(B*(x₃-x₁) - 5*S) ≤ (x₂-x₁)*(n*I₃) := by gcongr; linarith
    have m5 : (x₂-x₁)*S ≤ (x₃-x₁)*S := by gcongr
    constructor <;> linarith
  have := mul_le_mul_of_nonneg_left hb n0.le
  linarith

/-- A place where a knot has to be close: `F` bends there, or it is an end of `D`. -/
def Edge (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ) : Prop := IsLeast D x ∨ IsGreatest D x ∨
  ∀ δ : ℝ, 0 < δ → ∃ x₁ x₂ x₃ κ : ℝ, 0 < κ ∧ Bend f D (x - δ) (x + δ) x₁ x₂ x₃ κ

/-- In both cases there is a knot nearby, if the count errors are small. -/
theorem Edge.near (hf : Integrable f) (h : Edge f D x) (hδ : 0 < δ) : ∃ κ : ℝ, 0 < κ ∧
    ∀ (n : ℕ) (X : Fin n → ℝ) (S : ℝ) (s : List Knot), 0 < n → 0 ≤ S →
      (∀ z ∈ knots D X, ∀ z' ∈ knots D X, z.1 < z'.1 → |dv f n z z'| ≤ S) → S < κ * n →
      IsBest f D X s → Padded D s → ∃ p ∈ s, |p.1 - x| ≤ δ := by
  rcases h with h | h | h
  · refine ⟨1, one_pos, fun n X S s _ _ _ _ hs hP => ?_⟩
    obtain ⟨p, hp, hpx⟩ := hP.low h.bddBelow x h.1
    have := h.2 ((core_iff.1 hs.1).2.2.1 p hp).1
    exact ⟨p, hp, by rw [le_antisymm hpx this]; simpa using hδ.le⟩
  · refine ⟨1, one_pos, fun n X S s _ _ _ _ hs hP => ?_⟩
    obtain ⟨p, hp, hpx⟩ := hP.high h.bddAbove x h.1
    have := h.2 ((core_iff.1 hs.1).2.2.1 p hp).1
    exact ⟨p, hp, by rw [le_antisymm this hpx]; simpa using hδ.le⟩
  · obtain ⟨x₁, x₂, x₃, κ, hκ, hB⟩ := h δ hδ
    have w : 0 < x₃ - x₁ := by linarith [hB.lt₁, hB.lt₂]
    refine ⟨κ/(10*(x₃-x₁)), by positivity, fun n X S s hn h0 hT hS hs hP =>
      exists_near hf hn hB hT h0 ?_ hs hP⟩
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hS
    linarith

end TameBins.FlatPiece
