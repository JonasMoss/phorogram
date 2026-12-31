module
public import GridCounts.StableThin
public import GridCounts.StableMissing
public import GridCounts.StableDeleteCount
import Mathlib.Tactic

/-! # New knots inside retained bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only count an insertion when the rival bin's two endpoints are both
present. This includes all the extra knots of an arbitrary refinement.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local



def insertedKnots (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots y m x j).filter (inBin x j y m)

variable {S : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem Route.inserted_nested (hx : Route S l r x j) (hy : Route S l r y m)
    (hsub : ∀ t ≤ j, x t ∈ y '' Iic m) :
    insertedKnots x j y m = missedKnots y m x j := by
  refine Finset.filter_true_of_mem fun i hi => ?_
  obtain ⟨t,ht,hl,hr⟩ := hx.missing_bracket hy hi
  exact ⟨t,ht,hsub t ht.le,hsub _ ht,hl,hr⟩

theorem Route.count_inserted (hx : Route S l r x j) (hy : Route S l r y m)
    (hsub : ∀ t ≤ j, x t ∈ y '' Iic m) :
    (m:ℝ)-j = ((insertedKnots x j y m).card:ℝ) := by
  rw [hx.inserted_nested hy hsub]
  exact hx.count_nested hy hsub

theorem insertedKnots_le {s d γ : ℝ} {W : ℝ → ℝ}
    (hx : turnNear S l r γ W x j) (hy : turnNear S l r γ W y m)
    (hfin : (S ∩ Icc l r).Finite) (hs : 0 < s) (hd : 0 < d) :
    ((insertedKnots x j y m).card:ℝ) ≤
      (deleteExceptions W s d y m).card + 18*γ/(s^2*d) := by
  refine delete_count hs hd ((thinKnots_partial hfin hx.1 hy.1 hs).trans ?_) (hy.steep hfin hs hd)
  unfold segmentValue
  linarith only [hx.2,hy.2]

theorem insert_scale {ε t u a L : ℝ} (ha : 0 < a) (ht : 0 < t) (hut : u*t^5 = 1) :
    18*(ε*a^5/36*L*u)/((a^2/t^2)^2*(a/t^2)) = ε/2*L*t := by
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  field_simp
  ring

end OracleCount.GridCone
