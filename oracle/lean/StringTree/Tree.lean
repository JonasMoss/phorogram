module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Trees that cut at the lowest point below the chord

Theorem 1 of section 1 of oracle/notes/raw-trees.md, for any function S on an interval [a,c].
In each bin the tree looks for a lowest point of S minus its chord. If it is below the chord, the
tree may cut there.

* `Tree pick stop a cs c`: a tree on [a,c] with the cuts cs, from left to right. The rule `pick`
  says which cuts are allowed and `stop` says where the tree may stop.
* `tree_minorant`: a full tree gives the greatest convex minorant of S.
* `tree_cuts`: every cut of every tree, full or not, is a point where the minorant touches S.
The tree for a sample is in StringTree/Sample.lean. -/

open Set
@[expose] public section
namespace OracleCount.StringTree

variable {S C : ℝ → ℝ} {a c p q x y : ℝ} {cs : List ℝ} {pick : ℝ → ℝ → ℝ → Prop}
  {stop : ℝ → ℝ → Prop}

/-- The line through the points of S at a and c. -/
noncomputable def chord (S : ℝ → ℝ) (a c x : ℝ) : ℝ := S a + (S c - S a) / (c - a) * (x - a)

/-- x is a lowest point of S minus its chord over the bin [a,c], and is below the chord. -/
def Lowest (S : ℝ → ℝ) (a x c : ℝ) : Prop :=
  S x < chord S a c x ∧ ∀ y ∈ Icc a c, S x - chord S a c x ≤ S y - chord S a c y

/-- The leftmost lowest point. -/
def FirstLowest (S : ℝ → ℝ) (a x c : ℝ) : Prop :=
  Lowest S a x c ∧ ∀ y ∈ Ico a x, S x - chord S a c x < S y - chord S a c y

/-- S is nowhere below its chord over the bin [a,c]. -/
def Done (S : ℝ → ℝ) (a c : ℝ) : Prop := ∀ y ∈ Icc a c, chord S a c y ≤ S y

/-- A tree on the bin [a,c]. Its cuts, from left to right, are the list cs. -/
inductive Tree (pick : ℝ → ℝ → ℝ → Prop) (stop : ℝ → ℝ → Prop) : ℝ → List ℝ → ℝ → Prop
  | leaf {a c : ℝ} (h : a < c) (hs : stop a c) : Tree pick stop a [] c
  | cut {a x c : ℝ} {l r : List ℝ} (hx : x ∈ Ioo a c) (hp : pick a x c)
      (hl : Tree pick stop a l x) (hr : Tree pick stop x r c) : Tree pick stop a (l ++ x :: r) c

/-- C is the greatest convex minorant of S on [a,c]. -/
structure Minorant (S : ℝ → ℝ) (a c : ℝ) (C : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Icc a c) C
  le : ∀ x ∈ Icc a c, C x ≤ S x
  greatest : ∀ D : ℝ → ℝ, ConvexOn ℝ (Icc a c) D → (∀ x ∈ Icc a c, D x ≤ S x) →
    ∀ x ∈ Icc a c, D x ≤ C x

/-- [p,q] is a bin of the tree on [a,c] with cuts cs: its ends are cuts or a or c, and there is no
cut inside. -/
def Bin (a : ℝ) (cs : List ℝ) (c p q : ℝ) : Prop :=
  p < q ∧ (p = a ∨ p ∈ cs) ∧ (q = c ∨ q ∈ cs) ∧ ∀ x ∈ cs, x ∉ Ioo p q

theorem chord_left : chord S a c a = S a := by simp [chord]

theorem chord_right (h : a < c) : chord S a c c = S c := by
  rw [chord, div_mul_cancel₀ _ (sub_pos.mpr h).ne']; ring

theorem chord_affine (y z s t : ℝ) (hst : s + t = 1) :
    chord S a c (s*y + t*z) = s * chord S a c y + t * chord S a c z := by
  obtain rfl : t = 1 - s := by linarith
  unfold chord; ring

/-- A convex function on [p,q] is below its chord. -/
theorem convex_le_chord (hC : ConvexOn ℝ (Icc a c) C) (hap : a ≤ p) (hqc : q ≤ c) (hpq : p < q)
    (hy : y ∈ Icc p q) : C y ≤ chord C p q y := by
  have h0 : 0 < q - p := sub_pos.mpr hpq
  have hst : (q-y)/(q-p) + (y-p)/(q-p) = 1 := by field_simp; ring
  have h := hC.2 (show p ∈ Icc a c from ⟨hap, hpq.le.trans hqc⟩)
    (show q ∈ Icc a c from ⟨hap.trans hpq.le, hqc⟩) (div_nonneg (by linarith [hy.2]) h0.le)
    (div_nonneg (by linarith [hy.1]) h0.le) hst
  simp only [smul_eq_mul] at h
  have e : (q-y)/(q-p)*p + (y-p)/(q-p)*q = y := by field_simp; ring
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [chord]; field_simp; ring

theorem chord_mono {D : ℝ → ℝ} (hpq : p < q) (hy : y ∈ Icc p q) (h1 : C p ≤ D p) (h2 : C q ≤ D q) :
    chord C p q y ≤ chord D p q y := by
  have h0 : 0 < q - p := sub_pos.mpr hpq
  have e (F : ℝ → ℝ) : chord F p q y = (F p * (q-y) + F q * (y-p)) / (q-p) := by
    rw [chord]; field_simp; ring
  rw [e, e]
  have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hy.2)
  have := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hy.1)
  gcongr

theorem chord_congr {D : ℝ → ℝ} (h1 : C p = D p) (h2 : C q = D q) : chord C p q = chord D p q := by
  funext y; rw [chord, chord, h1, h2]

theorem chord_convex (d : ℝ) (s : Set ℝ) (hs : Convex ℝ s) :
    ConvexOn ℝ s fun y => chord S a c y + d := by
  refine ⟨hs, fun y _ z _ s t _ _ hst => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  rw [chord_affine y z s t hst]
  linear_combination (-d) * hst

/-- Two convex functions that meet at x, on a line below both, make one convex function. -/
theorem glue {C D : ℝ → ℝ} {d : ℝ} (hC : ConvexOn ℝ (Icc a x) C)
    (hD : ConvexOn ℝ (Icc x c) D) (h1 : ∀ y ∈ Icc a x, chord S p q y + d ≤ C y)
    (h2 : ∀ y ∈ Icc x c, chord S p q y + d ≤ D y) (e1 : C x = chord S p q x + d)
    (e2 : D x = chord S p q x + d) : ConvexOn ℝ (Icc a c) fun y => if y ≤ x then C y else D y := by
  refine LinearOrder.convexOn_of_lt (convex_Icc a c) fun y hy z hz hyz s t hs ht hst => ?_
  simp only [smul_eq_mul]
  have hw := chord_affine (S := S) (a := p) (c := q) y z s t hst
  obtain rfl : t = 1 - s := by linarith
  have w1 : y < s*y + (1-s)*z := by nlinarith
  have w2 : s*y + (1-s)*z < z := by nlinarith
  rcases le_or_gt z x with hzx | hzx
  · rw [ite_eq_left (w2.le.trans hzx), ite_eq_left (hyz.le.trans hzx), ite_eq_left hzx]
    exact hC.2 ⟨hy.1, hyz.le.trans hzx⟩ ⟨hz.1, hzx⟩ hs.le ht.le hst
  rcases lt_or_ge x y with hxy | hxy
  · rw [ite_eq_right (hxy.trans w1).not_ge, ite_eq_right hxy.not_ge, ite_eq_right hzx.not_ge]
    exact hD.2 ⟨hxy.le, hy.2⟩ ⟨hzx.le, hz.2⟩ hs.le ht.le hst
  rw [ite_eq_left hxy, ite_eq_right hzx.not_ge]
  set w := s*y + (1-s)*z with hwd
  have g1 := h1 y ⟨hy.1, hxy⟩
  have g2 := h2 z ⟨hzx.le, hz.2⟩
  split_ifs with hwx
  · -- w is between y and x
    have hyx : y < x := w1.trans_le hwx
    have h0 : 0 < x - y := sub_pos.mpr hyx
    have k := convex_le_chord hC hy.1 le_rfl hyx (y := w) ⟨w1.le, hwx⟩
    have k2 := chord_affine (S := S) (a := p) (c := q) y x ((x-w)/(x-y)) ((w-y)/(x-y))
      (by field_simp; ring)
    rw [show (x-w)/(x-y)*y + (w-y)/(x-y)*x = w by field_simp; ring] at k2
    have k3 : chord C y x w = (x-w)/(x-y) * C y + (w-y)/(x-y) * C x := by
      rw [chord]; field_simp; ring
    have k4 : (x-w)/(x-y) ≤ s := by
      rw [div_le_iff₀ h0, hwd]; nlinarith
    have k5 : (w-y)/(x-y) = 1 - (x-w)/(x-y) := by field_simp; ring
    rw [k5] at k2 k3
    rw [k3, e1] at k
    nlinarith [mul_le_mul_of_nonneg_right k4 (sub_nonneg.mpr g1),
      mul_le_mul_of_nonneg_left g2 ht.le]
  · push Not at hwx
    have h0 : 0 < z - x := sub_pos.mpr hzx
    have k := convex_le_chord hD le_rfl hz.2 hzx (y := w) ⟨hwx.le, w2.le⟩
    have k2 := chord_affine (S := S) (a := p) (c := q) x z ((z-w)/(z-x)) ((w-x)/(z-x))
      (by field_simp; ring)
    rw [show (z-w)/(z-x)*x + (w-x)/(z-x)*z = w by field_simp; ring] at k2
    have k3 : chord D x z w = (z-w)/(z-x) * D x + (w-x)/(z-x) * D z := by
      rw [chord]; field_simp; ring
    have k4 : (w-x)/(z-x) ≤ 1-s := by
      rw [div_le_iff₀ h0, hwd]; nlinarith
    have k5 : (z-w)/(z-x) = 1 - (w-x)/(z-x) := by field_simp; ring
    rw [k5] at k2 k3
    rw [k3, e2] at k
    nlinarith [mul_le_mul_of_nonneg_right k4 (sub_nonneg.mpr g2),
      mul_le_mul_of_nonneg_left g1 hs.le]

theorem Tree.lt (h : Tree pick stop a cs c) : a < c := by
  cases h with
  | leaf h => exact h
  | cut hx => exact hx.1.trans hx.2

/-- Cuts lie inside the bin. -/
theorem Tree.mem (h : Tree pick stop a cs c) : ∀ x ∈ cs, x ∈ Ioo a c := by
  induction h with
  | leaf => simp
  | @cut a x c l r hx hp hl hr il ir =>
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact ⟨(il y h).1, (il y h).2.trans hx.2⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact hx
    · exact ⟨hx.1.trans (ir y h).1, (ir y h).2⟩

/-- A bin of a tree is a bin of one of its two branches. -/
theorem bin_node {l r : List ℝ} (hx : x ∈ Ioo a c) (hl : ∀ y ∈ l, y ∈ Ioo a x)
    (hr : ∀ y ∈ r, y ∈ Ioo x c) (h : Bin a (l ++ x :: r) c p q) :
    (q ≤ x ∧ Bin a l x p q) ∨ (x ≤ p ∧ Bin x r c p q) := by
  obtain ⟨hpq, hp, hq, hi⟩ := h
  simp only [List.mem_append, List.mem_cons] at hp hq hi
  have hxi := hi x (.inr (.inl rfl))
  rcases le_or_gt q x with h | h
  · refine .inl ⟨h, hpq, ?_, ?_, fun y hy => hi y (.inl hy)⟩
    · rcases hp with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr h1
      · linarith
      · linarith [(hr _ h1).1]
    · rcases hq with h1 | h1 | h1 | h1
      · linarith [hx.2]
      · exact .inr h1
      · exact .inl h1
      · linarith [(hr _ h1).1]
  · have h' : x ≤ p := by by_contra h2; exact hxi ⟨not_le.mp h2, h⟩
    refine .inr ⟨h', hpq, ?_, ?_, fun y hy => hi y (.inr (.inr hy))⟩
    · rcases hp with h1 | h1 | h1 | h1
      · linarith [hx.1]
      · linarith [(hl _ h1).2]
      · exact .inl h1
      · exact .inr h1
    · rcases hq with h1 | h1 | h1 | h1
      · exact .inl h1
      · linarith [(hl _ h1).2]
      · linarith
      · exact .inr h1

/-- The line through a lowest point parallel to the chord is below S. -/
theorem Lowest.line (h : Lowest S a x c) :
    ∀ y ∈ Icc a c, chord S a c y + (S x - chord S a c x) ≤ S y := fun y hy => by
  linarith [h.2 y hy]

/-- **A full tree gives the greatest convex minorant**: it is S at the ends and at the cuts, and a
line on each bin. -/
theorem tree_minorant (hpick : ∀ a x c, pick a x c → Lowest S a x c)
    (h : Tree pick (Done S) a cs c) : ∃ C, Minorant S a c C ∧
      ∀ p q, Bin a cs c p q → ∀ y ∈ Icc p q, C y = chord S p q y := by
  induction h with
  | @leaf a c h hs =>
    refine ⟨chord S a c, ⟨by simpa using chord_convex (S := S) (a := a) (c := c) 0 _ (convex_Icc a c),
      hs, fun D hD hle y hy => ?_⟩, fun p q hb y _ => ?_⟩
    · exact (convex_le_chord hD le_rfl le_rfl h hy).trans
        (chord_mono h hy (hle a ⟨le_rfl, h.le⟩) (hle c ⟨h.le, le_rfl⟩))
    · obtain ⟨-, hp, hq, -⟩ := hb
      simp only [List.not_mem_nil, or_false] at hp hq
      rw [hp, hq]
  | @cut a x c l r hx hp hl hr il ir =>
    obtain ⟨C, hC, bC⟩ := il
    obtain ⟨D, hD, bD⟩ := ir
    have hlow := hpick a x c hp
    have k1 := hC.greatest _ (chord_convex (S := S) (a := a) (c := c) (S x - chord S a c x) _
      (convex_Icc a x)) fun y hy => hlow.line y ⟨hy.1, hy.2.trans hx.2.le⟩
    have k2 := hD.greatest _ (chord_convex (S := S) (a := a) (c := c) (S x - chord S a c x) _
      (convex_Icc x c)) fun y hy => hlow.line y ⟨hx.1.le.trans hy.1, hy.2⟩
    have m1 : x ∈ Icc a x := ⟨hx.1.le, le_rfl⟩
    have m2 : x ∈ Icc x c := ⟨le_rfl, hx.2.le⟩
    have e1 : C x = S x := le_antisymm (hC.le x m1) (by linarith [k1 x m1])
    have e2 : D x = S x := le_antisymm (hD.le x m2) (by linarith [k2 x m2])
    refine ⟨fun y => if y ≤ x then C y else D y, ⟨glue hC.convex hD.convex k1 k2 (by rw [e1]; ring)
      (by rw [e2]; ring), fun y hy => ?_, fun E hE hle y hy => ?_⟩, fun p q hb y hy => ?_⟩
    · split_ifs with h
      · exact hC.le y ⟨hy.1, h⟩
      · exact hD.le y ⟨(not_le.mp h).le, hy.2⟩
    · split_ifs with h
      · exact hC.greatest E (hE.subset (Icc_subset_Icc le_rfl hx.2.le) (convex_Icc _ _))
          (fun z hz => hle z ⟨hz.1, hz.2.trans hx.2.le⟩) y ⟨hy.1, h⟩
      · exact hD.greatest E (hE.subset (Icc_subset_Icc hx.1.le le_rfl) (convex_Icc _ _))
          (fun z hz => hle z ⟨hx.1.le.trans hz.1, hz.2⟩) y ⟨(not_le.mp h).le, hy.2⟩
    · simp only
      rcases bin_node hx hl.mem hr.mem hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left (hy.2.trans h1)]; exact bC p q h2 y hy
      · rcases h1.trans hy.1 |>.eq_or_lt with h3 | h3
        · subst h3; rw [ite_eq_left le_rfl, e1, ← e2]; exact bD p q h2 x hy
        · rw [ite_eq_right h3.not_ge]; exact bD p q h2 y hy

/-- **Every cut is a point where the minorant touches S**, also if the tree stops early. -/
theorem tree_cuts (hpick : ∀ a x c, pick a x c → Lowest S a x c) (h : Tree pick stop a cs c)
    (hC : Minorant S a c C) (ha : C a = S a) (hc : C c = S c) : ∀ x ∈ cs, C x = S x := by
  induction h with
  | leaf => simp
  | @cut a x c l r hx hp hl hr il ir =>
    have hlow := hpick a x c hp
    have k := hC.greatest _ (chord_convex (S := S) (a := a) (c := c) (S x - chord S a c x) _
      (convex_Icc a c)) hlow.line
    have m : x ∈ Icc a c := ⟨hx.1.le, hx.2.le⟩
    have e : C x = S x := le_antisymm (hC.le x m) (by linarith [k x m])
    have s1 : Icc a x ⊆ Icc a c := Icc_subset_Icc le_rfl hx.2.le
    have s2 : Icc x c ⊆ Icc a c := Icc_subset_Icc hx.1.le le_rfl
    have c1 := hC.convex.subset s1 (convex_Icc _ _)
    have c2 := hC.convex.subset s2 (convex_Icc _ _)
    have M1 : Minorant S a x C := by
      refine ⟨c1, fun y hy => hC.le y (s1 hy), fun D hD hle y hy => ?_⟩
      have g := glue (S := S) (p := a) (q := c) (d := S x - chord S a c x) (hD.sup c1) c2
        (fun y hy => (k y (s1 hy)).trans le_sup_right) (fun y hy => k y (s2 hy))
        (by simp only [Pi.sup_apply, e, sup_eq_right.mpr (hle x ⟨hx.1.le, le_rfl⟩)]; ring)
        (by rw [e]; ring)
      have := hC.greatest _ g (fun z hz => by
        simp only [Pi.sup_apply]; split_ifs with h
        · exact sup_le (hle z ⟨hz.1, h⟩) (hC.le z hz)
        · exact hC.le z hz) y (s1 hy)
      simp only [hy.2, ite_true, Pi.sup_apply] at this
      exact le_sup_left.trans this
    have M2 : Minorant S x c C := by
      refine ⟨c2, fun y hy => hC.le y (s2 hy), fun D hD hle y hy => ?_⟩
      have g := glue (S := S) (p := a) (q := c) (d := S x - chord S a c x) c1 (hD.sup c2)
        (fun y hy => k y (s1 hy)) (fun y hy => (k y (s2 hy)).trans le_sup_right)
        (by rw [e]; ring)
        (by simp only [Pi.sup_apply, e, sup_eq_right.mpr (hle x ⟨le_rfl, hx.2.le⟩)]; ring)
      have := hC.greatest _ g (fun z hz => by
        simp only [Pi.sup_apply]; split_ifs with h
        · exact hC.le z hz
        · exact sup_le (hle z ⟨(not_le.mp h).le, hz.2⟩) (hC.le z hz)) y (s2 hy)
      simp only [Pi.sup_apply] at this
      split_ifs at this with h
      · obtain rfl : x = y := le_antisymm hy.1 h
        rw [e]; exact hle x hy
      · exact le_sup_left.trans this
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact il M1 ha e y h
    rcases List.mem_cons.mp h with rfl | h
    · exact e
    · exact ir M2 e hc y h

end OracleCount.StringTree
