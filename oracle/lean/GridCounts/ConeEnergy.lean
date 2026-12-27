module
public import GridCounts.ConePath

/-! # Energy bounds for the two approaches to a spike

Section 3, Lemma 1 of ratio-one-general.md. Work with the drifted height W
(after removal of an affine function) and the unpriced energy E. A tangent
bound for the noise telescopes through arbitrarily many short bins. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The two buffers are [-256,0] and [1,257]. Within (0,1) a narrow
transition zone at each end is allowed. Only sites on the grid matter. -/
structure Spike (S : Set ℝ) (W : ℝ → ℝ) (t : ℝ) : Prop where
  site : t ∈ S
  centre : |t-1/2| ≤ 1/10^11
  low : 1/100000 ≤ W t
  high : W t ≤ 101/10^7
  buffer : ∀ z ∈ S, z ∈ Icc (-256) 0 ∨ z ∈ Icc 1 257 → |W z| ≤ 1/10^18
  floor : ∀ z ∈ S, z ∈ Icc (-256) 257 → -(1/100000) ≤ W z
  wall : ∀ z ∈ S, 1/10^11 < z → z < 1-1/10^11 → |z-1/2| ≤ 1/10^11 ∨ 5 ≤ W z
  cone : ∀ z ∈ S, |z-1/2| ≤ 1/10^11 → W t + 300000 * |z-t| ≤ W z

/-- A path joining buffer knots with unpriced energy within the comparator
allowance. E is bounded below by noise plus cubic bias. -/
structure Cheap (S : Set ℝ) (W : ℝ → ℝ) (E : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : Prop where
  mem : ∀ i ≤ n, x i ∈ S
  inc : ∀ i < n, x i < x (i+1)
  left : x 0 ∈ Icc (-256) 0
  right : x n ∈ Icc 1 257
  lower : ∀ i < n, (W (x (i+1)) - W (x i))^2 / (x (i+1) - x i) +
    (1-1/10^12)*(x (i+1)-x i)^3/12 ≤ E (x i) (x (i+1))
  total : pathCost E x 0 n ≤ 1/48 + 1/10^9

variable {S : Set ℝ} {W : ℝ → ℝ} {t : ℝ} {E : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {i j k n : ℕ}

theorem path_join (E : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (h : i ≤ j) (h' : j ≤ k) :
    pathCost E x i j + pathCost E x j k = pathCost E x i k :=
  Finset.sum_Ico_consecutive _ h h'

theorem path_next (E : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) :
    pathCost E x i (i+1) = E (x i) (x (i+1)) := by
  unfold pathCost
  rw [Finset.sum_Ico_succ_top (le_refl i)]
  simp

namespace Cheap
variable (h : Cheap S W E x n)
include h

theorem mono (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.inc j hj).le

theorem bounds (hi : i ≤ n) : x i ∈ Icc (-256) 257 :=
  ⟨h.left.1.trans (h.mono (Nat.zero_le i) hi), (h.mono hi le_rfl).trans h.right.2⟩

theorem cubic (hi : i < n) :
    (1-1/10^12)*(x (i+1)-x i)^3/12 ≤ E (x i) (x (i+1)) :=
  (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (h.inc i hi).le))).trans
    (h.lower i hi)

theorem nonneg (hj : j ≤ n) : 0 ≤ pathCost E x i j := by
  apply Finset.sum_nonneg
  intro k hk
  have hk' : k < n := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hj
  have := sub_pos.mpr (h.inc k hk')
  exact le_trans (by positivity) (h.cubic hk')

theorem part {u v : ℕ} (hui : u ≤ i) (hij : i ≤ j) (hjv : j ≤ v) (hv : v ≤ n) :
    pathCost E x i j ≤ pathCost E x u v := by
  linarith only [path_join E x hui hij, path_join E x (hui.trans hij) hjv,
    h.nonneg (i := u) (hij.trans (hjv.trans hv)), h.nonneg (i := j) hv]

/-- The same affine minorant on every edge cancels all intermediate values. -/
theorem tangent_sum (hij : i ≤ j) (hj : j ≤ n) (v : ℝ) :
    2*v*(W (x j)-W (x i)) ≤ pathCost E x i j + v^2*(x j-x i) := by
  let F := fun k => 2*v*W (x k) - v^2*x k
  have hstep (k : ℕ) (hk : k < n) : F (k+1)-F k ≤ E (x k) (x (k+1)) := by
    let d := x (k+1)-x k
    let y := W (x (k+1))-W (x k)
    have hd : 0 < d := sub_pos.mpr (h.inc k hk)
    have hu : 2*v*y-v^2*d ≤ y^2/d := by
      rw [le_div_iff₀ hd]
      nlinarith [sq_nonneg (y-v*d)]
    have he : F (k+1)-F k = 2*v*y-v^2*d := by unfold F y d; ring
    rw [he]
    exact hu.trans ((le_add_of_nonneg_right (show 0 ≤ (1-1/10^12)*d^3/12 by positivity)).trans
      (h.lower k hk))
  have hs : F j - F i ≤ pathCost E x i j := by
    rw [← Finset.sum_Ico_sub F hij]
    exact Finset.sum_le_sum (fun k hk => hstep k (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hj))
  unfold F at hs
  linarith

theorem edge_cost (hi : i < n) : E (x i) (x (i+1)) ≤ 1/48 + 1/10^9 := by
  rw [← path_next E x i]
  exact (h.part (Nat.zero_le _) (Nat.le_succ _) hi le_rfl).trans h.total

theorem short (hi : i < n) : x (i+1) - x i < 3/4 := by
  by_contra! hle
  have hc := pow_le_pow_left₀ (by norm_num) hle 3
  linarith only [hc, h.cubic hi, h.edge_cost hi]

theorem no_wall (s : Spike S W t) (hi : i ≤ n) : W (x i) < 5 := by
  have h0 := (abs_le.mp (s.buffer _ (h.mem 0 (by omega)) (.inl h.left))).2
  have hs := h.tangent_sum (Nat.zero_le i) hi (1/100)
  have he := h.part (le_refl 0) (Nat.zero_le i) hi le_rfl
  linarith only [h0,hs,he,h.left.1,(h.bounds hi).2,h.total]

/-- Every edge in a subpath with very little energy is short. -/
theorem tiny {a b : ℕ} (ha : a ≤ i) (hb : i < b) (hbn : b ≤ n)
    (he : pathCost E x a b ≤ 2/10^9) : x (i+1)-x i < 1/200 := by
  have h1 := h.part ha (Nat.le_succ _) hb hbn
  rw [path_next] at h1
  by_contra! hle
  have hc := pow_le_pow_left₀ (by norm_num) hle 3
  linarith only [hc, h.cubic (hb.trans_le hbn), h1, he]

end Cheap

/-- The first change of a predicate between two vertices. -/
theorem first_change {P : ℕ → Prop} (hij : i ≤ j) (hl : ¬ P i) (hr : P j) :
    ∃ k, i ≤ k ∧ k < j ∧ ¬ P k ∧ P (k+1) := by
  classical
  have he : ∃ k, i ≤ k ∧ P k := ⟨j,hij,hr⟩
  have hs := Nat.find_spec he
  have hu := Nat.find_min' he ⟨hij,hr⟩
  have hn : Nat.find he ≠ i := fun h => hl (h ▸ hs.2)
  refine ⟨Nat.find he - 1,by omega,by omega,?_,?_⟩
  · exact fun hp => Nat.find_min he (by omega : Nat.find he - 1 < Nat.find he) ⟨by omega,hp⟩
  · rw [Nat.sub_add_cancel (by omega)]; exact hs.2

end OracleCount.GridCone
