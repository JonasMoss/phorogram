module
public import GridCounts.StableBlockCover
public import GridCounts.StableRunEnds
public import GridCounts.StableMissing
public import GridCounts.StableVariation
import Mathlib.Tactic

/-! # Propagating height bounds on a stretch of missed knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On a best path, the error from extending its first edge as a line is
at most the square of its span. Compare the two lines using either
heights at both ends of the stretch or a height and a slope at the start.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {W : ℝ → ℝ} {S T U : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ}
  {a b c d i j m M : ℕ} {A B X Y H : ℝ}

private theorem BestPath.slope_span (hx : BestPath S (fee W id 0) x j)
    (hai : a ≤ i) (hij : i < j) :
    |edgeSlope W (x i) (x (i+1)) - edgeSlope W (x a) (x (a+1))| ≤
      ((x (i+1)-x (a+1))+(x i-x a))/2 := by
  induction i,hai using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    refine (abs_sub_le _ (edgeSlope W (x i) (x (i+1))) _).trans
      ((add_le_add (hx.turn_le_avg hij) (ih (by omega))).trans ?_)
    apply le_of_eq
    ring

private theorem splitChord_shift (W : ℝ → ℝ) (p q u v : ℝ) :
    splitChord W q u v = splitChord W p u v + edgeSlope W u v * (q-p) := by
  unfold splitChord edgeSlope
  ring

/-- The initial edge, continued as an affine function, tracks the path
with a quadratic error independent of the number of intervening knots. -/
theorem BestPath.knot_distance (hx : BestPath S (fee W id 0) x j)
    (hai : a ≤ i) (hij : i ≤ j) (hX : x i - x a ≤ X) :
    |W (x i) - splitChord W (x i) (x a) (x (a+1))| ≤ X^2 := by
  have h₀ : x a ≤ x i := hai.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun h => (hx.mono h hij).le)
  have hpos := (sub_nonneg.mpr h₀).trans hX
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hX hpos)
  induction i,hai using Nat.le_induction with
  | base => simp [splitChord]
  | succ i hai ih =>
    have hi : i < j := hij
    have h₁ := hx.inc i hi
    have h₂ := hx.inc a (hai.trans_lt hi)
    have h₃ : x a ≤ x i := hai.eq_or_lt.elim (fun e => e ▸ le_rfl)
      (fun h => (hx.mono h hi.le).le)
    have h₄ := ih hi.le ((sub_le_sub h₁.le le_rfl).trans hX) h₃
    have h₅ : |edgeSlope W (x i) (x (i+1)) - edgeSlope W (x a) (x (a+1))| ≤ X :=
      (hx.slope_span hai hi).trans (by linarith only [hX,h₁,h₂])
    have he : edgeSlope W (x i) (x (i+1)) * (x (i+1)-x i) = W (x (i+1))-W (x i) :=
      div_mul_cancel₀ _ (sub_pos.mpr h₁).ne'
    rw [splitChord_shift W (x i),show x (i+1)-x a = (x i-x a)+(x (i+1)-x i) by ring,
      mul_add]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h₄
      (show |(edgeSlope W (x i) (x (i+1)) - edgeSlope W (x a) (x (a+1))) *
        (x (i+1)-x i)| ≤ X * (x (i+1)-x i) by
          rw [abs_mul,abs_of_pos (sub_pos.mpr h₁)]
          exact mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr h₁.le))))
    rw [sub_mul,he]
    congr 1
    ring

private theorem chord_between {p q u v s t z : ℝ}
    (hp : |splitChord W p u v - splitChord W p s t| ≤ H)
    (hq : |splitChord W q u v - splitChord W q s t| ≤ H)
    (hpz : p ≤ z) (hzq : z ≤ q) :
    |splitChord W z u v - splitChord W z s t| ≤ H := by
  rcases (hpz.trans hzq).eq_or_lt with he|hlt
  · rwa [hpz.antisymm (hzq.trans_eq he.symm)] at hp
  have he : (q-p)*(splitChord W z u v - splitChord W z s t) =
      (q-z)*(splitChord W p u v - splitChord W p s t) +
      (z-p)*(splitChord W q u v - splitChord W q s t) := by
    rw [splitChord_shift W p z,splitChord_shift W p z,splitChord_shift W p q,
      splitChord_shift W p q]
    ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  rw [← abs_of_pos (sub_pos.mpr hlt), ← abs_mul, he,abs_of_pos (sub_pos.mpr hlt)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hpz),abs_of_nonneg (sub_nonneg.mpr hzq)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hzq))
    (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hpz))).trans (le_of_eq ?_)
  ring

theorem BestPath.chord_distance (hx : BestPath S (fee W id 0) x j)
    (hai : a ≤ i) (hij : i < j) (hX : x (i+1) - x a ≤ X)
    {p : ℝ} (h₀ : x i ≤ p) (h₁ : p ≤ x (i+1)) :
    |splitChord W p (x i) (x (i+1)) - splitChord W p (x a) (x (a+1))| ≤ X^2 := by
  refine chord_between ?_ ?_ h₀ h₁
  · rw [show splitChord W (x i) (x i) (x (i+1)) = W (x i) by simp [splitChord]]
    exact hx.knot_distance hai hij.le ((sub_le_sub (hx.inc i hij).le le_rfl).trans hX)
  · rw [show splitChord W (x (i+1)) (x i) (x (i+1)) = W (x (i+1)) by
      simp [splitChord,(sub_pos.mpr (hx.inc i hij)).ne']]
    exact hx.knot_distance (by omega) hij hX

private theorem gap_three {p q s t K : ℝ} (hp : |p-q| ≤ X^2)
    (hq : |q-s| ≤ K) (ht : |t-s| ≤ Y^2) (hH : K+X^2+Y^2 ≤ H) :
    |p-t| ≤ H := by
  rw [abs_sub_comm] at ht
  rw [add_comm K] at hH
  exact (abs_sub_le _ s _).trans ((add_le_add
    ((abs_sub_le _ q _).trans (add_le_add hp hq)) ht).trans hH)

private theorem Route.stripRun_of_lines (hx : Route S l r x j) (hy : Route S l r y m)
    (hx' : BestPath T (fee W id 0) x j) (hy' : BestPath U (fee W id 0) y m)
    (hb : b ≤ j) (hc : c < m) (hd : d < m) (h₀ : y c < x a) (h₁ : x b < y (d+1))
    (hX : x b - x a ≤ X) (hY : y (d+1) - y c ≤ Y)
    (hm : ∀ k, a ≤ k → k ≤ b → ∃ n < m, y n < x k ∧ x k < y (n+1))
    {K : ℝ} (hl : ∀ z, x a ≤ z → z ≤ x b →
      |splitChord W z (x a) (x (a+1)) - splitChord W z (y c) (y (c+1))| ≤ K)
    (hH : K+X^2+Y^2 ≤ H) :
    stripRun H W x a b y m := by
  have hx₀ (k : ℕ) (ha : a ≤ k) (hk : k ≤ b) : x a ≤ x k :=
    hx.mono.monotoneOn ((ha.trans hk).trans hb) (hk.trans hb) ha
  have hx₁ (k : ℕ) (hk : k ≤ b) : x k ≤ x b :=
    hx.mono.monotoneOn (hk.trans hb) hb hk
  have hy₁ (n : ℕ) (hn : n ≤ d+1) : y n - y c ≤ Y :=
    (sub_le_sub (hy.mono.monotoneOn (hn.trans hd) (show d+1 ≤ m from hd) hn) le_rfl).trans hY
  constructor
  · intro k hak hkb
    obtain ⟨n,hn,hn₀,hn₁⟩ := hm k hak hkb
    have hcn : c < n+1 := (hy.mono.lt_iff_lt hc.le (show n+1 ≤ m from hn)).mp
      ((h₀.trans_le (hx₀ k hak hkb)).trans hn₁)
    have hnd : n < d+1 := (hy.mono.lt_iff_lt hn.le (show d+1 ≤ m from hd)).mp
      ((hn₀.trans_le (hx₁ k hkb)).trans h₁)
    refine ⟨n,hn,hn₀,hn₁,gap_three ?_ (hl _ (hx₀ k hak hkb) (hx₁ k hkb)) ?_ hH⟩
    · exact hx'.knot_distance hak (hkb.trans hb) ((sub_le_sub (hx₁ k hkb) le_rfl).trans hX)
    · exact hy'.chord_distance (by omega) hn (hy₁ _ hnd) hn₀.le hn₁.le
  · intro k hak hkb n hn hn₀ hn₁
    have hleft := (hx₀ k hak hkb.le).trans_lt hn₀
    have hright := hn₁.trans_le (hx₁ (k+1) hkb)
    have hcn : c < n := (hy.mono.lt_iff_lt hc.le hn).mp (h₀.trans hleft)
    have hnd : n < d+1 := (hy.mono.lt_iff_lt hn (show d+1 ≤ m from hd)).mp (hright.trans h₁)
    rw [abs_sub_comm]
    exact gap_three (hx'.chord_distance hak (hkb.trans_le hb)
      ((sub_le_sub (hx₁ _ hkb) le_rfl).trans hX) hn₀.le hn₁.le)
      (hl _ hleft.le hright.le) (hy'.knot_distance hcn.le hn (hy₁ n hnd.le)) hH

private theorem Route.bounded_of_lines (hx : Route S l r x j) (hy : Route S l r y m)
    (hx' : BestPath T (fee W id 0) x j) (hy' : BestPath U (fee W id 0) y m)
    (hmiss : ∀ k, i ≤ k → k ≤ i+M → k ∈ missedKnots x j y m)
    (hc : c < m) (hd : d < m) (hc₀ : y c < x (i+1)) (hd₁ : x (i+1+M) < y (d+1))
    (hX : x (i+1+M)-x (i+1) ≤ X) (hY : y (d+1)-y c ≤ Y)
    {K : ℝ} (hl : ∀ z, x (i+1) ≤ z → z ≤ x (i+1+M) →
      |splitChord W z (x (i+1)) (x (i+2)) - splitChord W z (y c) (y (c+1))| ≤ K)
    (hH : K+X^2+Y^2 ≤ H) : i ∈ boundedStarts W H M x j y m := by
  have hj := (mem_filter.mp (hmiss (i+M) (by omega) le_rfl)).2.1
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,
    hx.stripRun_of_lines hy hx' hy' (by omega) hc hd hc₀ hd₁ hX hY ?_ hl hH⟩
  intro k h₀ h₁
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact hy.missing_bracket hx (hmiss k (by omega) (by omega))

/-- Comparing the heights just at the two ends suffices. Neither
the number of intervening y bins nor a minimum spacing is needed. -/
theorem Route.bounded_of_endpoints (hx : Route S l r x j) (hy : Route S l r y m)
    (hx' : BestPath T (fee W id 0) x j) (hy' : BestPath U (fee W id 0) y m)
    (hmiss : ∀ k, i ≤ k → k ≤ i+M → k ∈ missedKnots x j y m)
    (hc : c < m) (hd : d < m)
    (hc₀ : y c < x (i+1)) (hd₀ : y d < x (i+1+M)) (hd₁ : x (i+1+M) < y (d+1))
    (hX : x (i+1+M)-x (i+1) ≤ X) (hY : y (d+1)-y c ≤ Y)
    (h₀ : |W (x (i+1))-splitChord W (x (i+1)) (y c) (y (c+1))| ≤ A)
    (h₁ : |W (x (i+1+M))-splitChord W (x (i+1+M)) (y d) (y (d+1))| ≤ A)
    (hH : A+2*(X^2+Y^2) ≤ H) : i ∈ boundedStarts W H M x j y m := by
  refine hx.bounded_of_lines hy hx' hy' hmiss hc hd hc₀ hd₁ hX hY
    (K := A+X^2+Y^2) ?_ (by linarith only [hH])
  intro z hz₀ hz₁
  have hj := (mem_filter.mp (hmiss (i+M) (by omega) le_rfl)).2.1
  have hcd : c < d+1 := (hy.mono.lt_iff_lt hc.le (show d+1 ≤ m from hd)).mp
    ((hc₀.trans_le (hz₀.trans hz₁)).trans hd₁)
  refine chord_between ?_ ?_ hz₀ hz₁
  · rw [show splitChord W (x (i+1)) (x (i+1)) (x (i+2)) = W (x (i+1)) by simp [splitChord]]
    exact h₀.trans (by linarith only [sq_nonneg X,sq_nonneg Y])
  · have hₓ := hx'.knot_distance (Nat.le_add_right (i+1) M) (by omega) hX
    have hᵧ := hy'.chord_distance (show c ≤ d by omega) hd hY hd₀.le hd₁.le
    rw [abs_sub_comm] at hₓ hᵧ
    exact gap_three hₓ h₁ hᵧ le_rfl

/-- Alternatively, control the initial height gap and the discrepancy
of the two initial slopes. The height cost of the latter is linear
in the span of the stretch. -/
theorem Route.bounded_of_slope (hx : Route S l r x j) (hy : Route S l r y m)
    (hx' : BestPath T (fee W id 0) x j) (hy' : BestPath U (fee W id 0) y m)
    (hmiss : ∀ k, i ≤ k → k ≤ i+M → k ∈ missedKnots x j y m)
    (hc : c < m) (hd : d < m)
    (hc₀ : y c < x (i+1)) (hd₁ : x (i+1+M) < y (d+1))
    (hX : x (i+1+M)-x (i+1) ≤ X) (hY : y (d+1)-y c ≤ Y)
    (h₀ : |W (x (i+1))-splitChord W (x (i+1)) (y c) (y (c+1))| ≤ A)
    (h₁ : |edgeSlope W (x (i+1)) (x (i+2)) - edgeSlope W (y c) (y (c+1))| ≤ B)
    (hH : A+B*X+X^2+Y^2 ≤ H) : i ∈ boundedStarts W H M x j y m := by
  refine hx.bounded_of_lines hy hx' hy' hmiss hc hd hc₀ hd₁ hX hY ?_ hH
  intro z hz₀ hz₁
  rw [splitChord_shift W (x (i+1)),splitChord_shift W (x (i+1)) z,
    show splitChord W (x (i+1)) (x (i+1)) (x (i+2)) = W (x (i+1)) by simp [splitChord],
    add_sub_add_comm,← sub_mul]
  refine (abs_add_le ..).trans (add_le_add h₀ ?_)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hz₀)]
  exact mul_le_mul h₁ ((sub_le_sub hz₁ le_rfl).trans hX)
    (sub_nonneg.mpr hz₀) ((abs_nonneg _).trans h₁)

end OracleCount.GridCone
