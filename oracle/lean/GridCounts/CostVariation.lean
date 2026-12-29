module
public import GridCounts.WindowAdjacent
public import GridCounts.ConeLocal
import Mathlib.Tactic

/-! # Total variation of the chord slopes of a minimizing chain

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
Each bin contributes to at most two adjacent spans in (3.1).
Only a negative price adds a term proportional to the number of bins.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def chordVariation (M : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1),
    |chordSlope M (x i) (x (i+1)) - chordSlope M (x (i+1)) (x (i+2))|

def residualVariation (M q : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1),
    |(chordSlope M (x i) (x (i+1)) - binMean q (x i) (x (i+1))) -
      (chordSlope M (x (i+1)) (x (i+2)) - binMean q (x (i+1)) (x (i+2)))|

variable {S : Set ℝ} {M g q : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} {p A B D E L : ℝ}

private theorem price_jump {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hL : 0 < L) (hl : 1/L ≤ b-a) (hr : 1/L ≤ c-b) :
    √(max (-p) 0*(c-a)/((b-a)*(c-b))) ≤ √(2*max (-p) 0*L) := by
  have h1 : 1/(b-a) ≤ L := by
    rw [div_le_iff₀ (sub_pos.mpr hab)]
    linarith only [(div_le_iff₀ hL).mp hl]
  have h2 : 1/(c-b) ≤ L := by
    rw [div_le_iff₀ (sub_pos.mpr hbc)]
    linarith only [(div_le_iff₀ hL).mp hr]
  apply Real.sqrt_le_sqrt
  calc
    _ = max (-p) 0 * (1/(b-a)+1/(c-b)) := by
      have := sub_pos.mpr hab
      have := sub_pos.mpr hbc
      field_simp
      ring
    _ ≤ max (-p) 0 * (L+L) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (le_max_right _ _)
    _ = _ := by ring

private theorem BestPath.span_sum {F : ℝ → ℝ → ℝ} (hx : BestPath S F x n) :
    (∑ i ∈ Finset.range (n-1), (x (i+2)-x i)) ≤ 2*(x n-x 0) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    have he (i : ℕ) : x (i+2)-x i = (x (i+2)-x (i+1))+(x (i+1)-x i) := by ring
    simp_rw [he,Finset.sum_add_distrib]
    rw [Finset.sum_range_sub (fun i => x (i+1)),Finset.sum_range_sub]
    linarith only [hx.inc 0 (by omega),hx.inc k (by omega)]

private theorem BestPath.variation_bound (hx : BestPath S (histogramFee M g p) x n)
    (ha : x 0 = A) (hb : x n = B) (hL : 0 < L) (hmesh : ∀ i < n, 1/L ≤ x (i+1)-x i)
    (v : ℕ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hj : ∀ i, i+2 ≤ n → A ≤ x i → x (i+2) ≤ B →
      v i ≤ H*(x (i+2)-x i) +
        √(max (-p) 0*(x (i+2)-x i)/((x (i+1)-x i)*(x (i+2)-x (i+1))))) :
    (∑ i ∈ Finset.range (n-1), v i) ≤ 2*H*(B-A) + n*√(2*max (-p) 0*L) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (n-1), (H*(x (i+2)-x i)+√(2*max (-p) 0*L)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h : i+2 ≤ n := by omega
      have hl := ha.symm.trans_le (hx.ordered (Nat.zero_le i) (by omega))
      have hr := (hx.ordered h le_rfl).trans_eq hb
      exact (hj i h hl hr).trans (add_le_add le_rfl
        (price_jump (hx.inc i (by omega)) (hx.inc (i+1) h) hL
          (hmesh i (by omega)) (hmesh (i+1) h)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hs := hx.span_sum
      rw [ha,hb] at hs
      exact add_le_add ((mul_le_mul_of_nonneg_left hs hH).trans_eq (by ring))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (sqrt_nonneg _))

theorem BestPath.chord_variation (hx : BestPath S (histogramFee M g p) x n)
    (hg : BoundedSlope A B D g) (ha : x 0 = A) (hb : x n = B)
    (hL : 0 < L) (hmesh : ∀ i < n, 1/L ≤ x (i+1)-x i) :
    chordVariation M x n ≤ 4*D*(B-A) + n*√(2*max (-p) 0*L) := by
  rw [show 4*D = 2*(2*D) by ring]
  have := hg.nonneg
  apply hx.variation_bound ha hb hL hmesh _ (by positivity)
  intro i hi hl hr
  exact adjacent_height_bound hg hl (hx.inc i (by omega)) (hx.inc (i+1) hi) hr (hx.no_merge hi)

theorem BestPath.residual_variation (hx : BestPath S (histogramFee M g p) x n)
    (hg : BoundedSlope A B D g) (hq : BoundedSlope A B E q) (ha : x 0 = A) (hb : x n = B)
    (hL : 0 < L) (hmesh : ∀ i < n, 1/L ≤ x (i+1)-x i) :
    residualVariation M q x n ≤ (4*D+2*E)*(B-A) + n*√(2*max (-p) 0*L) := by
  rw [show 4*D+2*E = 2*(2*D+E) by ring]
  have hD := hg.nonneg
  have hE := hq.nonneg
  apply hx.variation_bound ha hb hL hmesh _ (by positivity)
  intro i hi hl hr
  have hab := hx.inc i (by omega)
  have hbc := hx.inc (i+1) hi
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [adjacent_height_bound hg hl hab hbc hr (hx.no_merge hi),
    hq.mean_contrast hl hab hbc hr]

end OracleCount.GridCone
