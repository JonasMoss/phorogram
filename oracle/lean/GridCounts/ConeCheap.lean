module
public import GridCounts.ConeFit

/-! # The unpriced energy between two buffer knots

Lemma 1 of oracle/notes/ratio-one-general.md, step 3. The target is close
to a line in slope. The comparator bounds the priced cost. Grid separation
bounds the subsidy on any edge by a multiple of the width, so the total
subsidy is small independently of the number of knots.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {q W : ℝ → ℝ} {S : Set ℝ} {t price mesh : ℝ}

theorem NearLine.dist (hq : NearLine q) (a b : ℝ) :
    (1-1/10^13)*|a-b| ≤ |q a-q b| ∧ |q a-q b| ≤ (1+1/10^13)*|a-b| := by
  obtain ⟨s, hs, he⟩ := hq.slope
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans (he b a)
  rw [abs_mul, hs, one_mul] at h
  exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩

theorem NearLine.lip (hq : NearLine q) (a b : ℝ) :
    |q a-q b| ≤ 11/10 * |a-b| :=
  (hq.dist a b).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

theorem NearLine.bias_bounds (hq : NearLine q) {a b : ℝ} (hab : a < b) :
    (1 - 1/10^12) * (b-a)^3 / 12 ≤ targetBias q a b ∧
      targetBias q a b ≤ (1 + 1/10^12) * (b-a)^3 / 12 := by
  apply targetBias_bounds hq.cont hab
  intro x _ y _
  have h := hq.dist x y
  have hl := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) h.1 2
  have hu := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [mul_pow, sq_abs, sq_abs] at hl hu
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hl
  · exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem Spike.comparatorData (hs : Spike S W t) (hq : NearLine q)
    (hd : ∀ z ∈ buffers, ∃ r ∈ S, |r-z| ≤ 1/10^11) (hp : price ≤ 1/10^26) :
    ComparatorData S (fee W q price) W t price := by
  refine ⟨hs.site, hs.centre, ⟨?_, hs.high⟩, hd, hs.buffer, hp, ?_⟩
  · norm_num
    exact hs.low
  · intro a _ b _ hab
    exact add_le_add_left (add_le_add_right (hq.bias_bounds hab).2 _) _

variable {x : ℕ → ℝ} {i j n : ℕ}

/-- Even when the price is negative, a bound per unit of length pays for
all the edges. The right-hand side depends only on the endpoints and the
priced cost of the segment. -/
theorem BestPath.unpriced (hx : BestPath S (fee W q price) x n)
    (hl : -(mesh/10^13) ≤ price)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a < b → mesh ≤ b-a)
    (hij : i ≤ j) (hj : j ≤ n) :
    pathCost (energy W q) x i j ≤ pathCost (fee W q price) x i j + (x j - x i)/10^13 := by
  unfold pathCost
  rw [← Finset.sum_Ico_sub x hij, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro k hk
  have hk' := (Finset.mem_Ico.mp hk).2.trans_le hj
  have hmesh := sep _ (hx.mem k hk'.le) _ (hx.mem (k+1) hk') (hx.inc k hk')
  unfold fee
  linarith only [hl, hmesh]

/-- Any segment of a best path joining the two buffers satisfies the
energy bound used to force the neighbours of the spike. -/
theorem BestPath.cheap (hx : BestPath S (fee W q price) x n)
    (hs : Spike S W t) (hq : NearLine q)
    (hd : ∀ z ∈ buffers, ∃ r ∈ S, |r-z| ≤ 1/10^11)
    (hp : price ≤ 1/10^26) (_hm : 0 < mesh) (hl : -(mesh/10^13) ≤ price)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a < b → mesh ≤ b-a)
    (hij : i < j) (hj : j ≤ n) (ha : x i ∈ Icc (-256) 0) (hb : x j ∈ Icc 1 257) :
    Cheap S W (energy W q) (fun k => x (i+k)) (j-i) := by
  have he := Nat.add_sub_of_le hij.le
  refine ⟨fun k hk => hx.mem (i+k) (by omega), fun k hk => hx.inc (i+k) (by omega),
    ha, ?_, ?_, ?_⟩
  · simpa only [he] using hb
  · intro k hk
    exact add_le_add_right (hq.bias_bounds (hx.inc (i+k) (by omega))).1 _
  · have cmp := hx.comparator (hs.comparatorData hq hd hp) hij.le hj ha hb
    have lower := hx.unpriced hl sep hij.le hj
    have reindex : pathCost (energy W q) (fun k => x (i+k)) 0 (j-i) =
        pathCost (energy W q) x i j := by
      simpa only [he, zero_add] using pathCost_shift (energy W q)
        (x := fun k => x (i+k)) (y := x) (a := 0) (b := i) (m := j-i)
        (fun r _ => by simp)
    rw [reindex]
    linarith only [cmp, lower, ha.1, hb.2]

end OracleCount.GridCone
