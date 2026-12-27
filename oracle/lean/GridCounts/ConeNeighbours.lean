module
public import GridCounts.ConeEnergy

/-! # The two knots just outside the spike

For Lemma 1, step 3 of ratio-one-general.md. The two long approach bins
use almost all the energy. Before the left one and after the right one,
even an arbitrarily long chain of tiny bins cannot reach half the tip height
in the narrow transition zone. No bound on the number of knots is used.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {W : ℝ → ℝ} {t : ℝ} {E : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {i j n : ℕ}

/-- i+1 and j are the first and last knots in the spike.
The neighbouring knots have indices i and j+1. -/
structure Neighbours (x : ℕ → ℝ) (n i j : ℕ) : Prop where
  order : i < j
  last : j < n
  left : x i ≤ 1/10^11
  firstTip : |x (i+1)-1/2| ≤ 1/10^11
  lastTip : |x j-1/2| ≤ 1/10^11
  right : 1-1/10^11 ≤ x (j+1)

namespace Cheap
variable (h : Cheap S W E x n)
include h

theorem neighbours (s : Spike S W t) : ∃ i j, Neighbours x n i j := by
  have h0 := h.left.2
  have hn := h.right.1
  obtain ⟨i,_,hin,h1,h2⟩ := first_change (P := fun k => 1/10^11 < x k)
    (Nat.zero_le n) (by linarith) (by linarith)
  obtain ⟨j,_,hjn,h3,h4⟩ := first_change (P := fun k => 1-1/10^11 ≤ x k)
    (Nat.zero_le n) (by linarith) (by linarith)
  have ha := le_of_not_gt h1
  have hb := lt_of_not_ge h3
  have hu : x (i+1) < 1-1/10^11 := by linarith [h.short hin]
  have hv : 1/10^11 < x j := by linarith [h.short hjn]
  have hij : i < j := by
    by_contra! he
    linarith [h.mono he hin.le]
  exact ⟨i,j,hij,hjn,ha,
    (s.wall _ (h.mem _ hin) h2 hu).resolve_right (not_le.mpr (h.no_wall s hin)),
    (s.wall _ (h.mem _ hjn.le) hv hb).resolve_right (not_le.mpr (h.no_wall s hjn.le)), h4⟩

private theorem approach (hi : i < n) (hl : 1/2-2/10^11 ≤ x (i+1)-x i) :
    1/96 - 1/10^11 ≤ E (x i) (x (i+1)) := by
  have h3 := pow_le_pow_left₀ (by norm_num) hl 3
  linarith only [h3,h.cubic hi]

theorem residual (r : Neighbours x n i j) :
    pathCost E x 0 i ≤ 2/10^9 ∧ pathCost E x (j+1) n ≤ 2/10^9 := by
  have hi := r.order
  have hj := r.last
  have hl := h.approach (hi.trans hj) (by linarith [r.left,(abs_le.mp r.firstTip).1])
  have hr := h.approach hj (by linarith [r.right,(abs_le.mp r.lastTip).2])
  have ht : pathCost E x 0 i + pathCost E x (j+1) n ≤ 2/10^9 := by
    linarith only [hl,hr,h.total,
      pathCost_add E x (Nat.zero_le i) (Nat.le_succ i), pathCost_single E x i,
      pathCost_add E x (Nat.zero_le (i+1)) (show i+1 ≤ j from hi),
      pathCost_add E x (Nat.zero_le j) (Nat.le_succ j), pathCost_single E x j,
      pathCost_add E x (Nat.zero_le (j+1)) (show j+1 ≤ n from hj),
      h.nonneg (i := i+1) hj.le]
  exact ⟨by linarith only [ht,h.nonneg (i := j+1) (le_refl n)],
    by linarith only [ht,h.nonneg (i := 0) (hi.trans hj).le]⟩

theorem left_height (s : Spike S W t) (r : Neighbours x n i j) : W (x i) ≤ W t / 2 := by
  have hi := (r.order.trans r.last).le
  have h0 := h.left.2
  rcases le_or_gt (x i) 0 with hv|hv
  · have hw := (abs_le.mp (s.buffer _ (h.mem i hi) (.inl ⟨(h.bounds hi).1,hv⟩))).2
    linarith only [hw,s.low]
  obtain ⟨k,_,hki,hk,hk'⟩ := first_change (P := fun u => 0 < x u)
    (Nat.zero_le i) (by linarith) hv
  have hw := (abs_le.mp (s.buffer _ (h.mem k (by omega))
    (.inl ⟨(h.bounds (by omega)).1,le_of_not_gt hk⟩))).2
  have he := (h.residual r).1
  have hd := h.tiny (Nat.zero_le k) hki hi he
  have hv := h.tangent_sum hki.le hi (1/2000)
  have hp := h.part (Nat.zero_le k) hki.le le_rfl hi
  linarith only [s.low,r.left,hw,he,hd,hv,hp,hk']

theorem right_height (s : Spike S W t) (r : Neighbours x n i j) : W (x (j+1)) ≤ W t / 2 := by
  have hj : j+1 ≤ n := r.last
  have hn := h.right.1
  rcases le_or_gt 1 (x (j+1)) with hv|hv
  · have hw := (abs_le.mp (s.buffer _ (h.mem _ hj) (.inr ⟨hv,(h.bounds hj).2⟩))).2
    linarith only [hw,s.low]
  obtain ⟨k,hjk,hkn,hk,hk'⟩ := first_change (P := fun u => 1 ≤ x u)
    hj (not_le.mpr hv) hn
  have hw := (abs_le.mp (s.buffer _ (h.mem _ hkn) (.inr ⟨hk',(h.bounds hkn).2⟩))).2
  have he := (h.residual r).2
  have hd := h.tiny hjk hkn le_rfl he
  have hv := h.tangent_sum (hjk.trans (Nat.le_succ k)) hkn (-1/2000)
  have hp := h.part (le_refl (j+1)) (hjk.trans (Nat.le_succ k)) hkn le_rfl
  linarith only [s.low,r.right,hw,he,hd,hv,hp,lt_of_not_ge hk]

end Cheap
end OracleCount.GridCone
