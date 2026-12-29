module
public import GridCounts.StableBlockCover
public import GridCounts.StableRunEnds
public import GridCounts.StableMissing
public import GridCounts.StableVariation
import Mathlib.Tactic

/-! # Propagating height bounds on a stretch of missed knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A best path stays within the square of its span of its first edge
extended as a line. Compare the two lines using either heights at
both ends of the stretch or a height and a slope at the start.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {W : ℝ → ℝ} {S T U : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ}
  {a b c d i j m M n : ℕ} {A B X Y H : ℝ}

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

end OracleCount.GridCone
