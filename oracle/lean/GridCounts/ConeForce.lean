module
public import GridCounts.ConeBridge
public import GridCounts.ConeBuffer

/-! # The common knot for finite optimal paths

Steps 2–4 of Lemma 1 in oracle/notes/ratio-one-general.md, in normalized
coordinates. The price can have either sign. No tie breaking is needed.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {W q : ℝ → ℝ} {t price mesh : ℝ} {x : ℕ → ℝ} {i j n : ℕ}

/-- Restriction preserves optimality even against competitors of different lengths. -/
theorem BestPath.restrict {F : ℝ → ℝ → ℝ} (hx : BestPath S F x n)
    (hij : i ≤ j) (hj : j ≤ n) :
    BestPath S F (fun k => x (i+k)) (j-i) := by
  refine ⟨fun k _ => hx.mem _ (by omega), fun k _ => hx.inc _ (by omega), ?_⟩
  intro y m h0 hm hmem hinc
  have eq := pathCost_shift F (x := fun k => x (i+k)) (y := x)
    (a := 0) (b := i) (m := j-i) (fun k _ => by simp)
  rw [zero_add, Nat.add_sub_of_le hij] at eq
  rw [eq]
  exact hx.segment hij hj y m h0 (by simpa only [Nat.add_sub_of_le hij] using hm) hmem hinc

/-- Replace the entire central segment by two edges through t. The savings
on the outer edges pay for any subsidy on all deleted inner bins. -/
theorem Cheap.forced (h : Cheap S W (energy W q) x n) (s : Spike S W t) (hq : NearLine q)
    (hx : BestPath S (fee W q price) x n) (hl : -(mesh/10^13) ≤ price)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a < b → mesh ≤ b-a) :
    ∃ i, Neighbours x n i (i+1) ∧ x (i+1) = t := by
  obtain ⟨i,j,r⟩ := h.neighbours s
  have hij : i+1 ≤ j := r.order
  have hj : j+1 ≤ n := r.last
  have opt := hx.two (i := i) (j := j+1) (by omega) hj s.site
    (by linarith [r.left, abs_le.mp s.centre]) (by linarith [r.right, abs_le.mp s.centre])
  rw [← pathCost_add _ _ r.order.le (Nat.le_succ j),
    ← pathCost_add _ _ (Nat.le_succ i) hij, pathCost_single, pathCost_single] at opt
  have inner := (h.nonneg (i := i+1) r.last.le).trans (hx.unpriced hl sep hij r.last.le)
  simp only [fee] at opt inner
  have zero : |x (i+1)-t| + |x j-t| ≤ 0 := by
    linarith only [opt, inner, h.left_move s hq r, h.right_move s hq r,
      neg_le_abs (x (i+1)-t), le_abs_self (x j-t)]
  have hi : x (i+1) = t := sub_eq_zero.mp (abs_nonpos_iff.mp
    (by linarith only [zero, abs_nonneg (x j-t)]))
  have he : i+1 = j := hij.eq_or_lt.resolve_right (fun hlt => by
    have := hx.mono hlt r.last.le
    linarith only [this, hi, zero, abs_nonneg (x (i+1)-t), le_abs_self (x j-t)])
  exact ⟨i, he.symm ▸ r, hi⟩

/-- Every optimal partition spanning both buffers contains the same interior
grid point. Only the path and the grid enter the spike and guard conditions. -/
theorem BestPath.spike (hx : BestPath S (fee W q price) x n)
    (s : Spike S W t) (hg : Guards S W) (hq : NearLine q)
    (hd : ∀ z ∈ buffers, ∃ r ∈ S, |r-z| ≤ 1/10^11)
    (hm : 0 < mesh) (sep : ∀ a ∈ S, ∀ b ∈ S, a < b → mesh ≤ b-a)
    (hl : -(mesh/10^13) ≤ price) (hp : price ≤ 1/10^26)
    (ha : x 0 ≤ -256) (hb : 257 ≤ x n) :
    ∃ k, 0 < k ∧ k < n ∧ x k = t := by
  obtain ⟨i,j,hij,hj,hu,hv⟩ := hx.buffer_knots hq (by linarith) hg hd ha hb
  have h := hx.cheap s hq hd hp hm hl sep hij hj hu hv
  obtain ⟨k,r,he⟩ := h.forced s hq (hx.restrict hij.le hj) hl sep
  have := r.last
  exact ⟨i+(k+1), by omega, by omega, he⟩

end OracleCount.GridCone
