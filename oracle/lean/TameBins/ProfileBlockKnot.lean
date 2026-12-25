module

public import TameBins.ProfileBlockTools
import Mathlib.Tactic

/-!
# Knots after isolated points: the bin with the isolated point

Lemmas 6 and 7 of `oracle/notes/contents-proof.md`. `Env.isolate`: the isolated point of a good
block has its own bin, and a place far to the left of it can be used as a knot. `Env.exchange`:
this bin costs at least as much as the closed bin from that place to the point.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TameBins.Profile.Blk
open OracleCount (Bins IsKnot)
open TameBins.Sparse (decay num)
open TameBins.Sparse.Det

variable {n : ℕ} {X : Fin n → ℝ} {V : ℝ → ℝ} {D Ξ : Set ℝ} {P : Bins}
  {a b l r x y q z r₀ Y b₀ M B u₀ : ℝ} {G : ℕ} {i j : Fin n}

/-- The bin `[l, r)` contains the observation `i` only, it ends before the block at `b` does, and no
bin meets `(a, l)`. The place `a` is far to the left of the observation. -/
structure Iso (V : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (P : Bins) (M r₀ b : ℝ) (G : ℕ) (i : Fin n)
    (a l r : ℝ) : Prop where
  mem : (l, r) ∈ P
  inside : X i ∈ Ico l r
  only : ∀ j, X j ∈ Ico l r → j = i
  right : V r < b + 2 * G + 1
  start : r₀ ≤ a
  le : a ≤ l
  dom : a ∈ D
  left : V a ≤ b + G - 2 * M - 2
  sep : ∀ e ∈ P, e.2 ≤ a ∨ l ≤ e.1

theorem Iso.knot (h : Iso V D X P M r₀ b G i a l r) : IsKnot P a := fun e he h1 =>
  (h.sep e he).resolve_right fun h2 => (h2.trans_lt h1).not_ge h.le

namespace Env

variable (h : Env V D X P Ξ M z r₀ Y b₀ y q)
include h

theorem pos_of_gt (hY : 0 < Y) (hx : r₀ < x) : 0 < V x := by
  have h1 := h.chart.strict r₀ x le_rfl hx (by rwa [h.chart.zero])
  rwa [h.chart.zero] at h1

/-- The isolated point is the only one in its block. -/
theorem block_only (hB : Block Ξ B G y b) (hb : 0 < b) (hbY : b + 2 * G + 1 < Y)
    (hi : V (X i) ∈ Ico (b + G) (b + G + 1)) (h1 : b ≤ V (X j)) (h2 : V (X j) < b + 2 * G + 1) :
    j = i := by
  have hG : (0 : ℝ) ≤ G := G.cast_nonneg
  have h0 : 0 < V (X j) := by linarith
  have h0' : V (X j) < Y := by linarith
  have h3 : b + G ≤ V (X j) := not_lt.1 fun h4 => h.num_zero hB.before h0 h0' ⟨h1, h4⟩
  have h5 : V (X j) < b + G + 1 := not_le.1 fun h4 => h.num_zero hB.after h0 h0' ⟨h4, h2⟩
  obtain ⟨ξ, hξ⟩ := ncard_eq_one.1 hB.one
  have h6 : V (X j) ∈ ({ξ} : Set ℝ) := hξ ▸ ⟨h.mem h0 h0', h3, h5⟩
  have h7 : V (X i) ∈ ({ξ} : Set ℝ) := hξ ▸ ⟨h.mem (by linarith [hi.1]) (by linarith [hi.2]), hi⟩
  exact h.inj (h.chart.inj h0 h0' (h6.trans h7.symm))

/-- The number of observations after a place in the block. -/
theorem right_count (hB : Block Ξ B G y b) (hb : 0 < b) (hbY : b + 2 * G + 1 + y < Y)
    (hi : V (X i) ∈ Ico (b + G) (b + G + 1)) {w u : ℝ} (hw : b ≤ V w) (hu : 0 ≤ u) (huy : u ≤ y)
    (hr : V r ≤ b + 2 * G + 1 + u) : (obs X w r : ℝ) ≤ B + 1 + 2 * u := by
  have h1 : obs X w r ≤ num Ξ (Icc (b + 2 * G + 1) (b + 2 * G + 1 + u)) + 1 := by
    refine h.obs_le_succ (c := X i) fun k hk => ?_
    have h2 := h.chart.mono hk.1
    have h3 := h.chart.mono hk.2.le
    rcases lt_or_ge (V (X k)) (b + 2 * G + 1) with h4 | h4
    · exact .inl (by rw [h.block_only hB hb (by linarith [h.room]) hi (by linarith) h4])
    · have hG : (0 : ℝ) ≤ G := G.cast_nonneg
      exact .inr ⟨by linarith, by linarith, h4, by linarith⟩
  have h2 : (obs X w r : ℝ) ≤ num Ξ (Icc (b + 2 * G + 1) (b + 2 * G + 1 + u)) + 1 := by
    exact_mod_cast h1
  linarith [hB.right u hu huy]

/-- The first gap: no bin with an observation to the left of `w` ends late. -/
theorem first_gap (hS : Sizes M B u₀ G) (hB : Block Ξ B G y b) (hb₀ : b₀ ≤ b) (hb : 0 < b)
    (hbY : b + 2 * G + 1 + y < Y) (hi : V (X i) ∈ Ico (b + G) (b + G + 1)) {w : ℝ}
    (hw : V w = b + B + 4) {e : ℝ × ℝ} (he : e ∈ P) (hj : X j ∈ Ico e.1 e.2) (hjw : X j < w) :
    V e.2 < b + B + 4 + u₀ := by
  obtain ⟨hM, hB1, hu₀⟩ := hS.pos
  have hG := hS.gap
  have hy := h.room
  have hY : 0 < Y := by linarith
  have hrw : r₀ < w := h.chart.lt_place (by linarith)
  by_contra! hr
  have hwe : w < e.2 := h.chart.lt_of_lt (by linarith)
  have hre : r₀ ≤ e.1 := not_lt.1 fun h1 => by linarith [h.cross e he h1]
  have hplace : ∀ k, X k ∈ Ico e.1 w → X k = r₀ ∨ 0 < V (X k) ∧ V (X k) < Y ∧
      V (X k) ∈ Icc (V e.1) b := by
    intro k hk
    rcases (hre.trans hk.1).eq_or_lt with h1 | h1
    · exact .inl h1.symm
    · have h2 := h.chart.mono hk.2.le
      refine .inr ⟨h.pos_of_gt hY h1, by linarith, h.chart.mono hk.1, not_lt.1 fun h3 => ?_⟩
      have := h.block_only hB hb (by linarith) hi h3.le (by linarith)
      subst this; linarith [hi.1]
  have hVe : V e.1 ≤ b := not_lt.1 fun h1 => by
    rcases hplace j ⟨hj.1, hjw⟩ with h2 | ⟨-, -, h2⟩
    · have := h.chart.mono (h2 ▸ hj.1)
      rw [h.chart.zero] at this; linarith
    · linarith [h2.1, h2.2]
  have h0 := h.chart.nonneg hre
  have hF : First X P e.1 e.1 e.2 := ⟨he, le_rfl, h.occ e he, fun _ h1 => h1⟩
  have hc : (obs X e.1 w : ℝ) ≤ 3 / 2 * (b - V e.1) + B + 1 := by
    have h1 : (obs X e.1 w : ℝ) ≤ num Ξ (Icc (V e.1) b) + 1 :=
      by exact_mod_cast h.obs_le_succ hplace
    linarith [hB.left _ h0 hVe]
  have := h.late_gap hS (h.near.fit.isKnot he).1 (h.near.dom e he).1 hre (hj.1.trans_lt hjw)
    (by linarith) hF (obs_pos.2 ⟨j, hj.1, hjw⟩) (by linarith) fun u hu huy hVr => by
      exact h.right_count hB hb hbY hi (by linarith) hu huy (by linarith)
  linarith

/-- **Lemma 6.** -/
theorem isolate (hS : Sizes M B u₀ G) (hB : Block Ξ B G y b) (hb₀ : b₀ ≤ b) (hb : 0 < b)
    (hbY : b + 2 * G + 1 + y < Y) (hi : V (X i) ∈ Ico (b + G) (b + G + 1)) :
    ∃ a l r, Iso V D X P M r₀ b G i a l r := by
  obtain ⟨hM, hB1, hu₀⟩ := hS.pos
  have hG := hS.gap
  have hy := h.room
  have hY : 0 < Y := by linarith
  obtain ⟨w, hw⟩ := h.chart.onto (b + B + 4) (by linarith) (by linarith)
  have hrw : r₀ < w := h.chart.lt_place (by linarith)
  obtain ⟨⟨l, r⟩, hlr, hil⟩ := h.near.fit.covers i
  dsimp only at hil
  have hVr : V (X i) ≤ V r := h.chart.mono hil.2.le
  have hrl : r₀ ≤ l := not_lt.1 fun h1 => by
    have := h.cross _ hlr h1; dsimp only at this; linarith [hi.1]
  have hwi : w < X i := h.chart.lt_of_lt (by linarith [hi.1])
  -- the bin has no observation to the left of `w`
  have hleft : ∀ j, X j ∈ Ico l r → w ≤ X j := fun j hj => not_lt.1 fun h1 => by
    have := h.first_gap hS hB hb₀ hb hbY hi hw hlr hj h1
    dsimp only at this; linarith [hi.1]
  -- the place `a`
  obtain ⟨a, hra, hal, haD, hVa, hsep⟩ : ∃ a, r₀ ≤ a ∧ a ≤ l ∧ a ∈ D ∧ V a ≤ b + B + 4 + u₀ ∧
      ∀ e ∈ P, e.2 ≤ a ∨ l ≤ e.1 := by
    have hs : ∀ e ∈ P, e.2 ≤ l ∨ l ≤ e.1 := fun e he => by
      rcases h.near.fit.sep e he _ hlr with h1 | h1 | h1
      · exact .inr (by rw [h1])
      · exact .inl h1
      · exact .inr ((hil.1.trans hil.2.le).trans h1)
    rcases (P.filter fun e => e.2 ≤ l).eq_empty_or_nonempty with h1 | h1
    · refine ⟨min l w, le_min hrl hrw.le, min_le_left _ _, ?_, ?_, fun e he => .inr ?_⟩
      · rcases min_choice l w with h2 | h2 <;> rw [h2]
        · exact (h.near.dom _ hlr).1
        · exact h.chart.dom w hrw (by linarith)
      · linarith [h.chart.mono (min_le_right l w)]
      · refine (hs e he).resolve_left fun h2 => ?_
        exact Finset.notMem_empty e (h1 ▸ Finset.mem_filter.2 ⟨he, h2⟩)
    · obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image _ Prod.snd h1
      obtain ⟨hdP, hdl⟩ := Finset.mem_filter.1 hd
      refine ⟨max r₀ d.2, le_max_left _ _, max_le hrl hdl, ?_, ?_, fun e he => ?_⟩
      · rcases max_choice r₀ d.2 with h2 | h2 <;> rw [h2]
        · exact h.start
        · exact (h.near.dom _ hdP).2
      · rcases max_choice r₀ d.2 with h2 | h2 <;> rw [h2]
        · rw [h.chart.zero]; linarith
        rcases lt_or_ge d.1 r₀ with h3 | h3
        · linarith [h.cross _ hdP h3]
        obtain ⟨j, hj⟩ := obs_pos.1 (h.occ d hdP)
        rcases lt_or_ge (X j) w with h4 | h4
        · exact (h.first_gap hS hB hb₀ hb hbY hi hw hdP hj h4).le
        · have h5 : X j < X i := (hj.2.trans_le hdl).trans_le hil.1
          have h6 := h.chart.mono h4
          have h7 := h.chart.mono h5.le
          have := h.block_only hB hb (by linarith) hi (by linarith) (by linarith [hi.2])
          subst this; exact absurd h5 (lt_irrefl _)
      · exact (hs e he).imp_left fun h2 =>
          (hmax e (Finset.mem_filter.2 ⟨he, h2⟩)).trans (le_max_right _ _)
  have hka : IsKnot P a := fun e he h1 =>
    (hsep e he).resolve_right fun h2 => (h2.trans_lt h1).not_ge hal
  have hafter : ∀ j, a ≤ X j → l ≤ X j := fun j hj => by
    obtain ⟨e, he, h1⟩ := h.near.fit.covers j
    exact ((hsep e he).resolve_left fun h2 => (h1.2.trans_le h2).not_ge hj).trans h1.1
  have hF : First X P a l r := ⟨hlr, hal, h.occ _ hlr, hafter⟩
  -- the second gap
  obtain ⟨w', hw'⟩ := h.chart.onto (b + G + 1) (by linarith) (by linarith)
  have hiw : X i < w' := h.chart.lt_of_lt (by linarith [hi.2])
  have hrV : V r < b + G + 1 + u₀ := by
    by_contra! hr
    have hwr : w' < r := h.chart.lt_of_lt (by linarith)
    have h1 : ∀ j, X j ∈ Ico a w' → j = i := fun j hj => by
      have h2 := h.chart.mono (hleft j ⟨hafter j hj.1, hj.2.trans hwr⟩)
      have h3 := h.chart.mono hj.2.le
      exact h.block_only hB hb (by linarith) hi (by linarith) (by linarith)
    have h2 : obs X a w' ≤ 1 := Finset.card_le_one.2 fun j hj k hk => by
      rw [h1 j (Finset.mem_filter.1 hj).2, h1 k (Finset.mem_filter.1 hk).2]
    have h3 : (obs X a w' : ℝ) ≤ 1 := by exact_mod_cast h2
    have := h.late_gap hS hka haD hra ((hal.trans hil.1).trans_lt hiw) (by linarith) hF
      (obs_pos.2 ⟨i, hal.trans hil.1, hiw⟩) (by linarith) fun u hu huy hVu => by
        exact h.right_count hB hb hbY hi (by linarith) hu huy (by linarith)
    linarith
  refine ⟨a, l, r, hlr, hil, fun j hj => ?_, by linarith, hra, hal, haD, by linarith, hsep⟩
  have h1 := h.chart.mono (hleft j hj)
  have h2 := h.chart.mono hj.2.le
  exact h.block_only hB hb (by linarith) hi (by linarith) (by linarith)

/-- **Lemma 7 (the exchange).** -/
theorem exchange (hra : r₀ ≤ a) (hal : a ≤ l) (hlx : l ≤ x) (hxr : x < r) (hrY : V r < Y)
    (hA : M + 1 / 2 ≤ V x - V a) :
    (1 - 2 * (V x - V a)) / (x - a) ≤ (1 - 2 * (V r - V l)) / (r - l) := by
  have hM := h.chart.pos
  have hz := h.chart.left
  have hax : a < x := h.chart.lt_of_lt (by linarith)
  have hxY : V x < Y := (h.chart.mono hxr.le).trans_lt hrY
  have h1 := h.conc a l x hra hal hlx hxY
  have h2 := h.chart.grow x r (by linarith) hxY hxr.le
  rw [min_eq_left hrY.le] at h2
  have h3 := Real.add_one_le_exp ((V r - V x) / M)
  have h0 := h.chart.mono hxr.le
  have hd : 0 ≤ (V r - V x) / M := div_nonneg (by linarith) hM.le
  -- the two lengths
  have h4 : (V r - V x) / M * (x - a) ≤ r - x := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ x - z),
      mul_le_mul_of_nonneg_left (by linarith : x - a ≤ x - z) hd]
  have h5 : (V r - V x) * (x - a) ≤ M * (r - x) := by
    have := mul_le_mul_of_nonneg_left h4 hM.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hM.ne'] at this
  have h6 : (V x - V l) * (x - a) ≤ (V x - V a) * (x - l) := by nlinarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h7 : V a ≤ V l := h.chart.mono hal
  have h8 := h.chart.mono hlx
  -- with `A = V x - V a` and `A' = V x - V l`: `(2 A' - 1) (x - a) ≤ (2 A - 1) (x - l)`
  have h9 : (2 * (V x - V l) - 1) * (x - a) ≤ (2 * (V x - V a) - 1) * (x - l) := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 * M ≤ 2 * (V x - V a) - 1)
    (by linarith : 0 ≤ r - x)]

end Env
end TameBins.Profile.Blk
