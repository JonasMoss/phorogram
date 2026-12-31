module
public import GridCounts.StableVisitResetSelect
public import GridCounts.StableTriple
public import GridCounts.StableMissing
import Mathlib.Tactic

/-! # Preserving regular interior knots between shared endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Outside the exceptional sites, each regular interior knot must occur
on the other near route. Count the corresponding inclusions.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}

def visitFaultTimes (W : ℝ → ℝ) (s R : ℝ) (x : ℕ → ℝ) (j : ℕ) : Finset ℝ :=
  (badTriple W s R x j).image fun i => x (i+1)

def visitResetClean (N : Finset ℝ) (W : ℝ → ℝ) (s R : ℝ) (x : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i+2 ≤ b →
    x (i+1)-x i ≤ s ∧ R ≤ |W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))| ∧
      x (i+1) ∉ N

theorem Route.visit_reset_clean (hx : Route S l r x j) (hb : b ≤ j)
    (h : ∀ p ∈ N ∪ visitFaultTimes W s R x j, p < x a ∨ x b < p) :
    visitResetClean N W s R x a b := by
  intro i hi hi'
  have hn : x (i+1) ∉ N ∪ visitFaultTimes W s R x j := by
    intro hm
    exact (h _ hm).elim (hx.mono (show a ≤ j by omega) (show i+1 ≤ j by omega)
      (show a < i+1 by omega)).asymm (hx.mono (show i+1 ≤ j by omega) hb hi').asymm
  obtain ⟨hn,ht⟩ := not_or.mp (mt mem_union.mpr hn)
  have hgood : i ∉ badTriple W s R x j := fun hh => ht (mem_image_of_mem _ hh)
  have hh := of_not_not (fun h' => hgood (mem_filter.mpr ⟨mem_range.mpr (by omega),h'⟩))
  exact ⟨hh.1,hh.2,hn⟩

theorem visitResetClean.shift (h : visitResetClean N W s R y c d)
    (he : ∀ i ≤ d-c, z (a+i) = y (c+i)) : visitResetClean N W s R z a (a+(d-c)) := by
  intro i hi hi'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have ht := h (c+k) (by omega) (by omega)
  simp only [Nat.add_assoc] at ht ⊢
  rw [he _ (by omega),he _ (by omega),he _ (by omega)]
  exact ht

theorem visitTurnCover.nested (hc : visitTurnCover S l r v s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j) (hy : Route S l r y m)
    (hx' : ∀ ⦃z n⦄, Route S l r z n →
      pathCost (fee W id v) x 0 j ≤ pathCost (fee W id v) z 0 n + γ)
    (hy' : ∀ ⦃z n⦄, Route S l r z n →
      pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) z 0 n + γ)
    (hb : b ≤ j) (hi : visitResetClean N W s R x a b)
    (hout : ∀ i ≤ j, i ≤ a ∨ b ≤ i → UsesSite y m (x i)) : j ≤ m := by
  have hn : ∀ i ≤ j, x i ∈ y '' Set.Iic m := by
    intro i hij
    by_cases ho : i ≤ a ∨ b ≤ i
    · exact hout _ hij ho
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨hw,ht,hn⟩ := hi i (by omega) (by omega)
      by_contra hno
      exact hc hx hx' i (by omega) hw ht hn ((visitAvoid.iff_costs hs).mpr ⟨y,m,hy,hno,hy'⟩)
  exact Nat.cast_le (α:=ℝ) |>.mp (sub_nonneg.mp
    ((Nat.cast_nonneg _).trans_eq (hx.count_nested hy hn).symm))

end OracleCount.GridCone
