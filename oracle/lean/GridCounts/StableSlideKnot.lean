module
public import GridCounts.StableSlideCell
public import GridCounts.StableCellCount
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-! # Centering an overlapping slide test at each long edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the cell two steps before the small strip containing the knot. The route used to count knots need not itself be as close to optimal as the two witnesses at a knot.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def slideIndex (h p : ℝ) := ⌊p/h⌋₊ - 2

def slideInterior (r h L : ℝ) :=
  (range (⌊r/h⌋₊ + 1)).filter fun i : ℕ => i*h+L ≤ r

def slideEligible (D h L : ℝ) (v : ℕ → (ℝ → ℝ) → ℤ)
    (w : Path × Path) (x : ℕ → ℝ) (i : ℕ) : Prop :=
  let b := slideIndex h (x (i+1))*h
  let a := v (slideIndex h (x (i+1))) (outsideTrace b (b+L) w)
  3*h ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ D/4 ∧ D ≤ x (i+2)-x (i+1) ∧
    x (i+2)-x (i+1) ≤ 4*D ∧ |edgeTurn (linePath w) (x i) (x (i+1)) (x (i+2))| ≤ D ∧
    |slideDir D a| * √L ≤ 1 ∧ edgeSlope (linePath w) (x (i+1)) (x (i+2)) ∈ slideBand D a

def slideClear (h L p : ℝ) (y : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ t ≤ m, y t ∉ Set.Ioo (p-3*h) (p+L)

def slideRival (S : Set ℝ) (r γ h L : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) : Prop :=
  ∃ z y j m a, turnNear S 0 r γ W z j ∧ turnNear S 0 r γ W y m ∧ a+2 ≤ j ∧
    z a = x i ∧ z (a+1) = x (i+1) ∧ z (a+2) = x (i+2) ∧ slideClear h L (x (i+1)) y m

def slideKnots (S : Set ℝ) (r D γ h L : ℝ) (v : ℕ → (ℝ → ℝ) → ℤ)
    (w : Path × Path) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).filter fun i => i+2 ≤ j ∧ slideEligible D h L v w x i ∧
    slideRival S r γ h L (linePath w) x i

variable {u r D γ h L : ℝ} {v : ℕ → (ℝ → ℝ) → ℤ} {w : Path × Path}
  {x : ℕ → ℝ} {j i N : ℕ} {S : Set ℝ}

theorem slideEligible.position (he : slideEligible D h L v w x i)
    (hx : Route S 0 r x j) (hi : i+2 ≤ j) (hh : 0 < h) (hD : L ≤ D) :
    let a := slideIndex h (x (i+1))
    a+2 = ⌊x (i+1)/h⌋₊ ∧ a*h+2*h ≤ x (i+1) ∧ x (i+1) < a*h+3*h ∧
      a ∈ slideInterior r h L := by
  intro a
  have hl := (hx.site (show i ≤ j by omega)).2.1
  have hr := (hx.site hi).2.2
  have hp : 2*h ≤ x (i+1) := by linarith only [he.1,hl,hh]
  have ha : a+2 = ⌊x (i+1)/h⌋₊ := by
    refine Nat.sub_add_cancel ((Nat.le_floor ?_) : 2 ≤ ⌊x (i+1)/h⌋₊)
    exact (le_div_iff₀ hh).mpr (by simpa using hp)
  have hm : a*h+2*h ≤ x (i+1) := by
    have ht := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (by linarith only [hp,hh]) hh.le :
      0 ≤ x (i+1)/h))
    rw [← ha] at ht
    push_cast at ht
    linarith only [ht]
  have hn := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x (i+1)/h))
  rw [← ha] at hn
  push_cast at hn
  have hr' : a*h+L ≤ r := by linarith only [hm,he.2.2.1,hr,hD,hh]
  refine ⟨ha,hm,by linarith only [hn],mem_filter.mpr ⟨mem_range.mpr ?_,hr'⟩⟩
  exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hh).mpr
    (by linarith only [hm,he.2.2.1,hr,hh,he.2.1,he.1])))

theorem slideIndex_occupied (hi : i+2 ≤ j)
    (ha : slideIndex h (x (i+1)) + 2 = ⌊x (i+1)/h⌋₊) (hL : L = N*h) :
    (slideIndex h (x (i+1)) + 2)/N ∈ occupiedCells L x j := by
  rw [ha,← Nat.floor_div_natCast,div_div,mul_comm h,hL]
  exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩

end OracleCount.GridCone
