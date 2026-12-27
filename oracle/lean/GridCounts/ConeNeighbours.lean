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
      path_join E x (Nat.zero_le i) (Nat.le_succ i), path_next E x i,
      path_join E x (Nat.zero_le (i+1)) (show i+1 ≤ j from hi),
      path_join E x (Nat.zero_le j) (Nat.le_succ j), path_next E x j,
      path_join E x (Nat.zero_le (j+1)) (show j+1 ≤ n from hj),
      h.nonneg (i := i+1) hj.le]
  exact ⟨by linarith only [ht,h.nonneg (i := j+1) (le_refl n)],
    by linarith only [ht,h.nonneg (i := 0) (hi.trans hj).le]⟩
