module

public import PseudoRegular.ChainSum
public import Mathlib.Data.Pi.Interval
import Mathlib.Tactic

open Finset Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {k : ℕ}

/-- Lattice of free vertices indexed from zero to M inclusive. -/
def chainLattice (k M : ℕ) : Finset (Fin (k+1) → ℤ) := Icc 0 (fun _ => M)

theorem chainLattice_card (k M : ℕ) : (chainLattice k M).card = (M+1)^(k+1) := by
  simp [chainLattice,Pi.card_Icc,Int.card_Icc]

/-- Child indexes on a common half-lattice, doubling the vertex coordinates. -/
def doubledRow (x : Fin (k+1) → ℤ) : ChainRow k → ℤ
  | .inl i => 2 * x i
  | .inr i => x i.castSucc + x i.succ

theorem doubledRow_injective : Function.Injective (doubledRow (k := k)) := by
  intro x y h
  funext i
  have he : 2 * x i = 2 * y i := congrFun h (.inl i)
  omega

theorem doubledRow_mem {M : ℕ} {x : Fin (k+1) → ℤ} (hx : x ∈ chainLattice k M)
    (r : ChainRow k) : 0 ≤ doubledRow x r ∧ doubledRow x r ≤ 2 * M := by
  have hh (i) : 0 ≤ x i ∧ x i ≤ M := ⟨(mem_Icc.mp hx).1 i,(mem_Icc.mp hx).2 i⟩
  rcases r with i | i
  · unfold doubledRow
    constructor <;> linarith [hh i]
  · unfold doubledRow
    constructor <;> linarith [hh i.castSucc,hh i.succ]

theorem doubledRow_sub (x y : Fin (k+1) → ℤ) (r : ChainRow k) :
    doubledRow (x-y) r = doubledRow x r - doubledRow y r := by
  rcases r with i | i <;> simp [doubledRow] <;> ring

theorem doubledRow_zero (x : Fin (k+1) → ℤ) (r : ChainRow k) :
    doubledRow x r = 0 ↔ chainRow x r = 0 := by
  rcases r with i | i <;> simp [doubledRow,chainRow]

theorem chainRow_le_doubled (x : Fin (k+1) → ℤ) (r : ChainRow k) :
    (chainRow x r).natAbs ≤ (doubledRow x r).natAbs := by
  rcases r with i | i <;> simp [doubledRow,chainRow]
  omega

theorem chainLattice_diff {M : ℕ} {x y : Fin (k+1) → ℤ} (hx : x ∈ chainLattice k M)
    (hy : y ∈ chainLattice k M) (r : ChainRow k) :
    (chainRow (x-y) r).natAbs ≤ 2*M := by
  apply (chainRow_le_doubled _ _).trans
  rw [doubledRow_sub]
  have h1 := doubledRow_mem hx r
  have h2 := doubledRow_mem hy r
  omega

end OracleCount.PseudoRegular
