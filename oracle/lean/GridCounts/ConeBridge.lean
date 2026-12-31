module
public import GridCounts.ConeCheap
public import GridCounts.ConeNeighbours

/-! # Forcing the tip between two buffer knots

Lemma 1, step 4 of oracle/notes/ratio-one-general.md. The height W already
includes the target drift. The right bin is parametrized in reverse so
that both moves use the same one-sided comparison.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {W q : ℝ → ℝ} {t price mesh : ℝ} {x : ℕ → ℝ} {i j n : ℕ}

private theorem flank {a c : ℝ} (s : Spike S W t)
    (ha : a ∈ S) (hb : a ∈ Icc (-256) 257) (hh : W a ≤ W t / 2)
    (hc : c ∈ S) (ht : |c-1/2| ≤ 1/10^11)
    (hw : 0 < |c-a|) (hw' : |c-a| < 3/4) (hl : 1/4 ≤ |t-a|)
    (hq : Continuous q) (lip : ∀ u v, |q u-q v| ≤ 11/10 * |u-v|) :
    Flank W (fun _ => 0) q t a c := by
  have hu : |t-a| ≤ 5/4 := by
    have h := abs_sub_le t c a
    have : |t-c| ≤ 2/10^11 := abs_le.mpr (by
      constructor <;> linarith [abs_le.mp ht, abs_le.mp s.centre])
    linarith
  refine ⟨hq, ?_, hw, hl, hu, s.cone c hc ht, s.low, by linarith [s.high],
    s.floor a ha hb, hh, by norm_num, by simp⟩
  intro u h₁ v h₂
  have h : max |c-a| |t-a| ≤ 5/4 := max_le (by linarith) hu
  have : |u-v| ≤ 5/4 := abs_le.mpr (by
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2])
  linarith only [this, lip u v]

private theorem left_edge {a c : ℝ} (h : a < c) :
    edge W (fun _ => 0) (fun u => q (a+u)) a c = energy W q a c := by
  simp [edge, energy, targetBias, abs_of_pos (sub_pos.mpr h)]

private theorem right_edge {b c : ℝ} (h : c < b) :
    edge W (fun _ => 0) (fun u => q (b-u)) b c = energy W q c b := by
  unfold edge energy
  rw [targetBias_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr h), sub_self, sub_zero,
    ← neg_sub (W b) (W c), neg_sq]

namespace Cheap
variable (h : Cheap S W (energy W q) x n)
include h

theorem left_move (s : Spike S W t) (hq : NearLine q) (r : Neighbours x n i j) :
    energy W q (x i) t + 1/4 * |x (i+1)-t| ≤ energy W q (x i) (x (i+1)) := by
  have hi := r.order.trans r.last
  have hw := sub_pos.mpr (h.inc i hi)
  have ht : 1/4 ≤ t-x i := by linarith [r.left, abs_le.mp s.centre]
  have f := flank (q := fun u => q (x i+u)) s (h.mem i hi.le) (h.bounds hi.le)
    (h.left_height s r) (h.mem _ hi) r.firstTip
    (by rwa [abs_of_pos hw]) (by rw [abs_of_pos hw]; exact h.short hi)
    (ht.trans (le_abs_self _)) (hq.cont.comp (continuous_const.add continuous_id))
    (fun u v => by simpa only [add_sub_add_left_eq_sub] using hq.lip (x i+u) (x i+v))
  simpa only [left_edge (show x i < t by linarith), left_edge (h.inc i hi)] using f.move

theorem right_move (s : Spike S W t) (hq : NearLine q) (r : Neighbours x n i j) :
    energy W q t (x (j+1)) + 1/4 * |x j-t| ≤ energy W q (x j) (x (j+1)) := by
  have hw := sub_pos.mpr (h.inc j r.last)
  have ht : 1/4 ≤ x (j+1)-t := by linarith [r.right, abs_le.mp s.centre]
  have f := flank (q := fun u => q (x (j+1)-u)) s (h.mem _ r.last) (h.bounds r.last)
    (h.right_height s r) (h.mem _ r.last.le) r.lastTip
    (by rwa [abs_sub_comm, abs_of_pos hw])
    (by rw [abs_sub_comm, abs_of_pos hw]; exact h.short r.last)
    (by rw [abs_sub_comm]; exact ht.trans (le_abs_self _))
    (hq.cont.comp (continuous_const.sub continuous_id))
    (fun u v => by
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm v u] using
        hq.lip (x (j+1)-u) (x (j+1)-v))
  simpa only [right_edge (show t < x (j+1) by linarith), right_edge (h.inc j r.last)]
    using f.move

end Cheap
end OracleCount.GridCone
