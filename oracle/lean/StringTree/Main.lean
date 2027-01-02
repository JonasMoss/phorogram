module

public import StringTree.Sample
import Mathlib.Tactic

/-! # Trees on a stretch where the string turns one way

Deterministic part of Theorem 1 of section 1 of oracle/notes/raw-trees.md for the taut string. `Rise`
says that the path P touches the upper wall at a and c and only turns up between them. Then P is the
greatest convex minorant of the wall there (`Rise.minorant`). So the full tree of StringTree/Tree.lean
has a cut at every vertex (`Rise.vertex`), P is a line on its bins (`Rise.line`), and the leftmost
lowest points are vertices (`Rise.first`). The theorems for samples are in StringTree/String.lean. -/

open Set
@[expose] public section
namespace OracleCount.StringTree
open TautString

variable {L U P : ℝ → ℝ} {ε a c x y z : ℝ} {m n : ℕ} {t w : ℕ → ℝ} {cs : List ℝ}
  {pick : ℝ → ℝ → ℝ → Prop} {stop : ℝ → ℝ → Prop}

/-- The bin to the right of a point. -/
theorem bin_right (h : Taut L U P ε m t w) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∃ i < m, t i ≤ x ∧ x < t (i+1) := by
  classical
  have hex : ∃ i, x < t (i+1) := ⟨m-1, by rw [Nat.sub_add_cancel h.pos, h.one]; exact h1⟩
  have h2 : Nat.find hex ≤ m-1 := Nat.find_min' hex (by
    rw [Nat.sub_add_cancel h.pos, h.one]; exact h1)
  refine ⟨Nat.find hex, by have := h.pos; omega, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h3 | h3
  · rw [h3, h.zero]; exact h0
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel h3] at this; exact not_lt.mp this

/-- The bin to the left of a point. -/
theorem bin_left (h : Taut L U P ε m t w) (h0 : 0 < x) (h1 : x ≤ 1) :
    ∃ i < m, t i < x ∧ x ≤ t (i+1) := by
  classical
  have hex : ∃ i, x ≤ t (i+1) := ⟨m-1, by rw [Nat.sub_add_cancel h.pos, h.one]; exact h1⟩
  have h2 : Nat.find hex ≤ m-1 := Nat.find_min' hex (by
    rw [Nat.sub_add_cancel h.pos, h.one]; exact h1)
  refine ⟨Nat.find hex, by have := h.pos; omega, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h3 | h3
  · rw [h3, h.zero]; exact h0
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel h3] at this; exact not_le.mp this

/-- Between a and c the path P only turns up, and at a and c it touches the upper wall. -/
structure Rise (U P : ℝ → ℝ) (ε : ℝ) (m : ℕ) (t w : ℕ → ℝ) (a c : ℝ) : Prop where
  nonneg : 0 ≤ a
  le_one : c ≤ 1
  left : P a = U a + ε
  right : P c = U c + ε
  up : ∀ i, i+1 < m → t (i+1) ∈ Ioo a c → w i < w (i+1)

theorem Rise.convex (h : Taut L U P ε m t w) (r : Rise U P ε m t w a c) :
    ConvexOn ℝ (Icc a c) P := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc _ _) fun {x y z} hx hz hxy hyz => ?_
  have x0 : 0 ≤ x := r.nonneg.trans hx.1
  have z1 : z ≤ 1 := hz.2.trans r.le_one
  obtain ⟨k, hk, hyk⟩ := h.exists_bin (x := y) ⟨x0.trans hxy.le, hyz.le.trans z1⟩
  obtain ⟨k₁, hk₁, hx1, hx2⟩ := bin_right h x0 (hxy.trans (hyz.trans_le z1))
  obtain ⟨k₂, hk₂, hz1, hz2⟩ := bin_left h (x0.trans_lt (hxy.trans hyz)) z1
  have hup (j : ℕ) (h1 : k₁ ≤ j) (h2 : j + 1 ≤ k₂) : w j ≤ w (j+1) :=
    (r.up j (by omega) ⟨by linarith [hx.1, h.mono (show k₁+1 ≤ j+1 by omega)],
      by linarith [hz.2, h.mono h2]⟩).le
  have hk1 : k ≤ k₂ := by
    by_contra! h1; linarith [hyk.1, h.mono (show k₂+1 ≤ k by omega)]
  have hk2 : k₁ ≤ k := by
    by_contra! h1; linarith [hyk.2, h.mono (show k+1 ≤ k₁ by omega)]
  have mon {i j : ℕ} (h1 : k₁ ≤ i) (h2 : i ≤ j) (h3 : j ≤ k₂) : w i ≤ w j := by
    induction j, h2 using Nat.le_induction with
    | base => exact le_rfl
    | succ j h4 ih => exact (ih (by omega)).trans (hup j (by omega) h3)
  have m1 := h.chord (c := w k) (j := k) (k := k₂+1) hk₂ (fun i h1 h2 => mon hk2 h1 (by omega))
    hyk.1 hyz.le hz2
  have m2 := h.neg.chord (c := -w k) (j := k₁) (k := k+1) hk (fun i h1 h2 =>
    neg_le_neg (mon h1 (by omega) hk1)) hx1 hxy.le hyk.2
  have m2' : P y - P x ≤ w k * (y-x) := by linarith
  exact ((div_le_iff₀ (sub_pos.2 hxy)).2 m2').trans ((le_div_iff₀ (sub_pos.2 hyz)).2 m1)

/-- The bin of P around a point, cut off at a and c, has ends on the wall. -/
theorem Rise.touch (h : Taut L U P ε m t w) (r : Rise U P ε m t w a c) {i : ℕ} (hi : i < m)
    (hx : x ∈ Icc a c) (hxi : x ∈ Icc (t i) (t (i+1))) :
    P (max a (t i)) = U (max a (t i)) + ε ∧ P (min c (t (i+1))) = U (min c (t (i+1))) + ε := by
  have key (j : ℕ) (hj : j+1 < m) (h1 : t (j+1) ∈ Ioo a c) : P (t (j+1)) = U (t (j+1)) + ε := by
    rcases h.turn j hj with h2 | h2
    · exact h2.2
    · exact absurd h2.1 (r.up j hj h1).not_gt
  constructor
  · rcases le_or_gt (t i) a with h1 | h1
    · rw [max_eq_left h1]; exact r.left
    rw [max_eq_right h1.le]
    rcases (hxi.1.trans hx.2).eq_or_lt with h2 | h2
    · rw [h2]; exact r.right
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := Nat.exists_eq_succ_of_ne_zero (by
      rintro rfl; rw [h.zero] at h1; linarith [r.nonneg])
    exact key j hi ⟨h1, h2⟩
  · rcases le_or_gt c (t (i+1)) with h1 | h1
    · rw [min_eq_left h1]; exact r.right
    rw [min_eq_right h1.le]
    rcases (hx.1.trans hxi.2).eq_or_lt with h2 | h2
    · rw [← h2]; exact r.left
    exact key i (by
      by_contra h3
      rw [show i+1 = m by omega, h.one] at h1; linarith [r.le_one]) ⟨h2, h1⟩

/-- Between a and c the path is the greatest convex minorant of the wall. -/
theorem Rise.minorant (h : Taut L U P ε m t w) (r : Rise U P ε m t w a c) :
    Minorant U a c fun x => P x - ε := by
  refine ⟨?_, fun x hx => ?_, fun D hD hle x hx => ?_⟩
  · have := (r.convex h).add_const (-ε)
    exact this.congr fun x _ => by simp [sub_eq_add_neg]
  · linarith [h.high x ⟨r.nonneg.trans hx.1, hx.2.trans r.le_one⟩]
  obtain ⟨i, hi, hxi⟩ := h.exists_bin (x := x) ⟨r.nonneg.trans hx.1, hx.2.trans r.le_one⟩
  obtain ⟨e1, e2⟩ := r.touch h hi hx hxi
  set p := max a (t i)
  set q := min c (t (i+1))
  have hpx : p ≤ x := max_le hx.1 hxi.1
  have hxq : x ≤ q := le_min hx.2 hxi.2
  have hap : a ≤ p := le_max_left _ _
  have hqc : q ≤ c := min_le_left _ _
  have dp := hle p ⟨hap, hpx.trans hx.2⟩
  have dq := hle q ⟨hx.1.trans hxq, hqc⟩
  rcases (hpx.trans hxq).eq_or_lt with h1 | h1
  · obtain rfl : p = x := le_antisymm hpx (h1 ▸ hxq)
    linarith
  · refine (convex_le_chord hD hap hqc h1 ⟨hpx, hxq⟩).trans
      ((chord_mono (D := fun x => P x - ε) h1 ⟨hpx, hxq⟩ (by linarith) (by linarith)).trans
        (le_of_eq ?_))
    have hp : p ∈ Icc (t i) (t (i+1)) := ⟨le_max_right _ _, hpx.trans hxi.2⟩
    have hq : q ∈ Icc (t i) (t (i+1)) := ⟨hxi.1.trans hxq, min_le_right _ _⟩
    have l1 := h.lin_sub hi hp hq
    have l2 := h.lin_sub hi hp hxi
    have h2 : q - p ≠ 0 := (sub_pos.mpr h1).ne'
    simp only [chord]
    rw [show P q - ε - (P p - ε) = w i * (q-p) by linarith, mul_div_cancel_right₀ _ h2]
    linarith

/-- The ends of [a,c] and all cuts of a tree are on the wall. -/
theorem Rise.cuts (h : Taut L U P ε m t w) (r : Rise U P ε m t w a c)
    (hpick : ∀ a x c, pick a x c → Lowest U a x c) (T : Tree pick stop a cs c) :
    ∀ x ∈ cs, P x = U x + ε := fun x hx => by
  have := tree_cuts hpick T (r.minorant h) (by linarith [r.left]) (by linarith [r.right]) x hx
  linarith

/-- On every bin of a full tree the path is a line. -/
theorem Rise.line (h : Taut L U P ε m t w) (r : Rise U P ε m t w a c)
    (hpick : ∀ a x c, pick a x c → Lowest U a x c) (T : Tree pick (Done U) a cs c) {p q : ℝ}
    (hb : Bin a cs c p q) : ∀ y ∈ Icc p q, P y = chord P p q y := by
  obtain ⟨C, hC, hl⟩ := tree_minorant hpick T
  have hM := r.minorant h
  have hsub : Icc p q ⊆ Icc a c := by
    refine Icc_subset_Icc ?_ ?_
    · rcases hb.2.1 with h1 | h1
      · exact h1.ge
      · exact (T.mem _ h1).1.le
    · rcases hb.2.2.1 with h1 | h1
      · exact h1.le
      · exact (T.mem _ h1).2.le
  have e (y : ℝ) (hy : y ∈ Icc a c) : P y - ε = C y :=
    le_antisymm (hC.greatest _ hM.convex hM.le y hy) (hM.greatest _ hC.convex hC.le y hy)
  have hp : p ∈ Icc p q := ⟨le_rfl, hb.1.le⟩
  have hq : q ∈ Icc p q := ⟨hb.1.le, le_rfl⟩
  have e1 := hl p q hb p hp
  have e2 := hl p q hb q hq
  rw [chord_left, ← e p (hsub hp)] at e1
  rw [chord_right hb.1, ← e q (hsub hq)] at e2
  intro y hy
  have e3 := hl p q hb y hy
  rw [← e y (hsub hy), chord, ← e1, ← e2] at e3
  rw [chord]
  rw [show P q - ε - (P p - ε) = P q - P p by ring] at e3
  linarith

/-- Every vertex between a and c is a cut of every full tree. -/
theorem Rise.vertex (h : Taut L U P ε m t w) (r : Rise U P ε m t w a c)
    (hpick : ∀ a x c, pick a x c → Lowest U a x c) (T : Tree pick (Done U) a cs c) {i : ℕ}
    (hi : i+1 < m) (hx : t (i+1) ∈ Ioo a c) : t (i+1) ∈ cs := by
  classical
  by_contra hn
  -- the bin of the tree around the vertex
  obtain ⟨p, hp, hp2⟩ := ((insert a cs.toFinset).filter (· < t (i+1))).exists_max_image id
    ⟨a, by simp [hx.1]⟩
  obtain ⟨q, hq, hq2⟩ := ((insert c cs.toFinset).filter (t (i+1) < ·)).exists_min_image id
    ⟨c, by simp [hx.2]⟩
  simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset, id] at hp hp2 hq hq2
  have hb : Bin a cs c p q := ⟨hp.2.trans hq.2, hp.1, hq.1, fun x hx1 hx2 => by
    rcases lt_trichotomy x (t (i+1)) with h1 | h1 | h1
    · exact (hp2 x ⟨.inr hx1, h1⟩).not_gt hx2.1
    · exact hn (h1 ▸ hx1)
    · exact (hq2 x ⟨.inr hx1, h1⟩).not_gt hx2.2⟩
  have hl := r.line h hpick T hb
  have h1 := h.lt i (by omega)
  have h2 := h.lt (i+1) hi
  let y := max p (t i)
  let z := min q (t (i+1+1))
  have y1 : y < t (i+1) := max_lt hp.2 h1
  have z1 : t (i+1) < z := lt_min hq.2 h2
  have ly := hl y ⟨le_max_left _ _, y1.le.trans hq.2.le⟩
  have lz := hl z ⟨hp.2.le.trans z1.le, min_le_left _ _⟩
  have lx := hl (t (i+1)) ⟨hp.2.le, hq.2.le⟩
  have s1 := h.lin_sub (i := i) (by omega) (x := y) (y := t (i+1)) ⟨le_max_right _ _, y1.le⟩
    ⟨h1.le, le_rfl⟩
  have s2 := h.lin_sub hi (x := t (i+1)) (y := z) ⟨le_rfl, h2.le⟩ ⟨z1.le, min_le_right _ _⟩
  rw [chord] at ly lz lx
  set k := (P q - P p) / (q - p)
  have k1 : w i = k := mul_right_cancel₀ (sub_pos.mpr y1).ne' (by linarith)
  have k2 : w (i+1) = k := mul_right_cancel₀ (sub_pos.mpr z1).ne' (by linarith)
  exact (r.up i hi hx).ne (k1.trans k2.symm)

/-- The leftmost lowest point is a vertex. -/
theorem Rise.first (h : Taut L U P ε m t w) (T : Tree (FirstLowest U) stop a cs c)
    (r : Rise U P ε m t w a c) : ∀ x ∈ cs, ∃ i, i+1 < m ∧ t (i+1) = x := by
  induction T with
  | leaf => simp
  | @cut a x c l r' hx hp hl hr il ir =>
    have ex := r.cuts h (fun _ _ _ h => h.1) (.cut hx hp hl hr) x (by simp)
    have r1 : Rise U P ε m t w a x := ⟨r.nonneg, hx.2.le.trans r.le_one, r.left, ex,
      fun i hi h1 => r.up i hi ⟨h1.1, h1.2.trans hx.2⟩⟩
    have r2 : Rise U P ε m t w x c := ⟨r.nonneg.trans hx.1.le, r.le_one, ex, r.right,
      fun i hi h1 => r.up i hi ⟨hx.1.trans h1.1, h1.2⟩⟩
    intro y hy
    rcases List.mem_append.mp hy with h1 | h1
    · exact il r1 y h1
    rcases List.mem_cons.mp h1 with rfl | h1
    swap
    · exact ir r2 y h1
    have hyI : y ∈ Icc a c := ⟨hx.1.le, hx.2.le⟩
    obtain ⟨i, hi, hi1, hi2⟩ := bin_right h (r.nonneg.trans hx.1.le) (hx.2.trans_le r.le_one)
    rcases hi1.eq_or_lt with h2 | h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := Nat.exists_eq_succ_of_ne_zero (by
        rintro rfl; rw [h.zero] at h2; linarith [r.nonneg, hx.1])
      exact ⟨j, hi, h2⟩
    exfalso
    obtain ⟨e1, e2⟩ := r.touch h hi hyI ⟨hi1, hi2.le⟩
    have hpy : max a (t i) < y := max_lt hx.1 h2
    have hyq : y < min c (t (i+1)) := lt_min hx.2 hi2
    have hap : a ≤ max a (t i) := le_max_left _ _
    have hqc : min c (t (i+1)) ≤ c := min_le_left _ _
    have hp1 : t i ≤ max a (t i) := le_max_right _ _
    have hq1 : min c (t (i+1)) ≤ t (i+1) := min_le_right _ _
    generalize max a (t i) = p at *
    generalize min c (t (i+1)) = q at *
    have s1 := h.lin_sub hi (x := p) (y := y) ⟨hp1, hpy.le.trans hi2.le⟩ ⟨hi1, hi2.le⟩
    have s2 := h.lin_sub hi (x := y) (y := q) ⟨hi1, hi2.le⟩ ⟨hi1.trans hyq.le, hq1⟩
    have g1 := hp.2 p ⟨hap, hpy⟩
    have g2 := hp.1.2 q ⟨hyI.1.trans hyq.le, hqc⟩
    simp only [chord] at g1 g2
    set k := (U c - U a) / (c - a)
    have k1 : k < w i := by
      by_contra! hc
      nlinarith [mul_le_mul_of_nonneg_right hc (sub_pos.mpr hpy).le]
    nlinarith [mul_lt_mul_of_pos_right k1 (sub_pos.mpr hyq)]

end OracleCount.StringTree
