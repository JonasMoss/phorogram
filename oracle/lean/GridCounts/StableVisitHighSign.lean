module
public import GridCounts.StableVisitHighEnd
import Mathlib.Tactic

/-! # The sign of the height gap on an end without meetings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Across one rival edge the sign propagates through every internal
reference knot, reversing the convention for the chord error there.
At a shared start the meeting test would already have succeeded.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {L : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ}
    {j m a b c d i k l r : ℕ}

private theorem visit_sign_trans {u v w : ℝ} (hu : 0 < u*v) (hw : 0 < v*w) :
    0 < u*w := by
  apply pos_of_mul_pos_right (a := v*v) _ (mul_self_nonneg _)
  rw [show v*v*(u*w) = u*v*(v*w) by ring]
  exact mul_pos hu hw

private theorem visit_sign_edge (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : b ≤ j) (hd : d ≤ m) (hf : visitFree (visitMeetAt W x y) a b c d)
    (hl : c ≤ l) (hld : l < d) (hai : a ≤ i) (hib : i < b) (hak : a ≤ k) (hkb : k < b)
    (h₁ : x i < y l) (h₂ : y l < x (i+1)) (h₃ : x k < y (l+1)) (h₄ : y (l+1) < x (k+1)) :
    0 < (W (y l) - splitChord W (y l) (x i) (x (i+1))) *
      (W (y (l+1)) - splitChord W (y (l+1)) (x k) (x (k+1))) := by
  have hy' := hy.inc l (hld.trans_le hd)
  have hik : i ≤ k := Nat.le_of_lt_succ ((hx.mono.lt_iff_lt
    (hib.trans_le hb).le (hkb.trans_le hb)).mp (h₁.trans (hy'.trans h₄)))
  rcases hik.eq_or_lt with rfl|hik
  · exact lt_of_not_ge fun h => hf i hai hib l hl hld
      (.inr (.inr (.inr (.inr (.inl ⟨h₁,hy',h₄,h⟩)))))
  let e (n : ℕ) := -(W (x n) - splitChord W (x n) (y l) (y (l+1)))
  have hk := hkb.trans_le hb
  have left (n) (hi : i < n) (hn : n ≤ k) : y l < x n :=
    h₂.trans_le (hx.mono.monotoneOn (hib.trans_le hb) (hn.trans hk.le) hi)
  have right (n) (hn : n ≤ k) : x n < y (l+1) :=
    (hx.mono.monotoneOn (hn.trans hk.le) hk.le hn).trans_lt h₃
  have along (n) (hi : i < n) (hn : n ≤ k) :
      0 < (W (y l) - splitChord W (y l) (x i) (x (i+1))) * e n := by
    induction n, hi using Nat.le_induction with
    | base =>
      unfold e
      rw [mul_neg,neg_pos]
      exact lt_of_not_ge fun h => hf i hai hib l hl hld
        (.inr (.inr (.inl ⟨h₁,h₂,right _ hn,h⟩)))
    | succ n hi ih =>
      have hn' := Nat.le_of_succ_le hn
      refine visit_sign_trans (ih hn') ?_
      unfold e
      rw [neg_mul_neg]
      exact lt_of_not_ge fun h => hf n (hai.trans (Nat.le_of_succ_le hi)) (hn'.trans_lt hkb) l hl hld
        (.inr (.inr (.inr (.inr (.inr ⟨left n hi hn',hx.inc n (hn'.trans_lt hk),
          right _ hn,h⟩)))))
  refine visit_sign_trans (along k hik le_rfl) ?_
  unfold e
  rw [neg_mul,neg_pos]
  exact lt_of_not_ge fun h => hf k hak hkb l hl hld
    (.inr (.inr (.inr (.inl ⟨left k hik le_rfl,h₃,h₄,h⟩))))

theorem visit_high_sign (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : b ≤ j) (hd : d ≤ m) (hf : visitFree (visitMeetAt W x y) a b c d)
    (hl : c ≤ l) (hlr : l < r) (hr : r ≤ d)
    (hai : a ≤ i) (hib : i < b) (hak : a ≤ k) (hkb : k < b)
    (h₁ : x i < y l) (h₂ : y l < x (i+1)) (h₃ : x k < y r) (h₄ : y r < x (k+1)) :
    0 < (W (y l) - splitChord W (y l) (x i) (x (i+1))) *
      (W (y r) - splitChord W (y r) (x k) (x (k+1))) := by
  induction r, hlr using Nat.le_induction generalizing k with
  | base => exact visit_sign_edge hx hy hb hd hf hl hr hai hib hak hkb h₁ h₂ h₃ h₄
  | succ r hrl ih =>
    have hrm : r < m := hr.trans hd
    have hcr : c ≤ r := hl.trans (Nat.le_of_succ_le hrl)
    have hx₀ := h₁.trans (hy.mono ((Nat.le_of_succ_le hrl).trans hrm.le) hrm.le hrl)
    have hx₁ := ((hy.inc r hrm).trans h₄).trans_le
      (hx.mono.monotoneOn (hkb.trans_le hb) hb hkb)
    let T := (Icc a b).filter fun n => x n ≤ y r
    have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hai,hib.le⟩,hx₀.le⟩⟩
    let n := T.max' ht
    obtain ⟨hn,hn'⟩ := mem_filter.mp (show n ∈ T from max'_mem T ht)
    obtain ⟨han,hnb⟩ := mem_Icc.mp hn
    have hnb' : n < b := hnb.lt_of_ne fun h => hx₁.not_ge (h ▸ hn')
    have h₅ := hn'.lt_of_ne fun h => hf n han hnb' r hcr hr (.inl h)
    have h₆ : y r < x (n+1) := lt_of_not_ge fun h =>
      (Nat.lt_succ_self n).not_ge (le_max' T _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨han.trans (Nat.le_succ _),hnb'⟩,h⟩))
    exact visit_sign_trans (ih (Nat.le_of_succ_le hr) han hnb' h₅ h₆)
      (visit_sign_edge hx hy hb hd hf hcr hr han hnb' hak hkb h₅ h₆ h₃ h₄)

end OracleCount.GridCone
