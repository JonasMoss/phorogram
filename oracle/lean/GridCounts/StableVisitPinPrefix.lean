module
public import GridCounts.StablePinSplit
public import GridCounts.StablePinPrice
import Mathlib.Tactic

/-! # Extending the constrained minimum along a reference path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Require the endpoints of each wide reference bin up to the current
knot. A competitor can replace an entire short section without
violating a new requirement. A single bin may have any width.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r D v : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ}
    {a b j m : ℕ}

def visitPinPrefix (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (D : ℝ) (x : ℕ → ℝ) (v : ℝ)
    (i : ℕ) := pinValue S l (x i) W D x i v

theorem Route.visit_pin_min (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ha : a ≤ j) (W : ℝ → ℝ) (D v : ℝ) :
    IsLeast (routeCosts S l (x a) (pinsWide D x a) (fee W id v))
      (visitPinPrefix S l W D x v a) :=
  Route.pin_min ⟨hx.left,rfl,fun i hi => hx.mem i (hi.trans ha),
    fun i hi => hx.inc i (hi.trans_le ha)⟩
    (hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (hx.site ha).2.2))) _ _ _

theorem Route.visit_pin_zero (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) : visitPinPrefix S l W D x v 0 = 0 := by
  obtain ⟨y,m,hy,_,he⟩ := mem_routeCosts.mp (hx.visit_pin_min hs (Nat.zero_le j) W D v).1
  have hm : m = 0 := by
    by_contra h
    exact (hy.mono (Nat.zero_le m) (le_refl m) (Nat.pos_of_ne_zero h)).ne
      (hy.left.trans (hy.right.trans hx.left).symm)
  rw [← he,hm]
  simp [pathCost]

theorem Route.visit_pin_extend (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hab : a ≤ b) (hb : b ≤ j) (hD : x b - x a ≤ D ∨ b = a+1)
    (hy : Route S (x a) (x b) y m) (W : ℝ → ℝ) (v : ℝ) :
    visitPinPrefix S l W D x v b ≤ visitPinPrefix S l W D x v a +
      pathCost (fee W id v) y 0 m := by
  obtain ⟨z,n,hz,hp,he⟩ := mem_routeCosts.mp (hx.visit_pin_min hs (hab.trans hb) W D v).1
  obtain ⟨f,d,hf,hu,hc⟩ := mem_routeCosts.mp
    (hz.join_pins hy (pinsWide_iff.mp hp) (fee W id v))
  apply (hx.visit_pin_min hs hb W D v).2
  refine mem_routeCosts.mpr ⟨f,d,hf,?_,by rw [hc,he]⟩
  intro i hi hi'
  by_cases h : i < a
  · have hm : i ∈ longBins x a D := mem_filter.mpr ⟨mem_range.mpr h,hi'⟩
    exact ⟨hu _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem x hm))),
      hu _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (fun k => x (k+1)) hm)))⟩
  rcases hD with hD|rfl
  · have hl := hx.mono.monotoneOn (hab.trans hb) (hi.le.trans hb) (le_of_not_gt h)
    have hr := hx.mono.monotoneOn (show i+1 ≤ j from hi.trans_le hb) hb (show i+1 ≤ b from hi)
    exact False.elim (hi'.not_ge ((sub_le_sub hr hl).trans hD))
  have heq : i = a := by omega
  subst i
  exact ⟨hu _ (mem_insert_self _ _),d,le_rfl,hf.right⟩

end OracleCount.GridCone
