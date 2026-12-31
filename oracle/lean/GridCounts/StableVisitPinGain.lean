module
public import GridCounts.StableVisitPinPrefix
import Mathlib.Tactic

/-! # Charging a local count change to two pinned minima

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Test the competing section at one price and the original section at
the opposite price. The whole cost of the comparison is a difference
of one increasing function along the reference path.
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

def visitPinGain (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (D : ℝ) (x : ℕ → ℝ) (v : ℝ)
    (i : ℕ) :=
  2*pathCost (fee W id 0) x 0 i -
    (visitPinPrefix S l W D x (-v) i + visitPinPrefix S l W D x v i)

theorem Route.visit_pin_self (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hab : a ≤ b) (hb : b ≤ j) (hD : x b - x a ≤ D ∨ b = a+1)
    (W : ℝ → ℝ) (v : ℝ) :
    visitPinPrefix S l W D x v b ≤ visitPinPrefix S l W D x v a +
      (pathCost (fee W id 0) x a b + ((b-a:ℕ):ℝ)*v) := by
  have hz : Route S (x a) (x b) (fun i => x (a+i)) (b-a) :=
    ⟨rfl,by simp [Nat.add_sub_of_le hab],fun i hi => hx.mem _ (by omega),
      fun i hi => hx.inc _ (by omega)⟩
  have he : pathCost (fee W id 0) (fun i => x (a+i)) 0 (b-a) =
      pathCost (fee W id 0) x a b := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hab] using
      pathCost_shift (fee W id 0) (x:=fun i => x (a+i)) (y:=x) (a:=0) (b:=a) (m:=b-a)
        (fun i _ => by simp)
  have h := hx.visit_pin_extend hs hab hb hD hz W v
  rwa [fee_path_price,he] at h

theorem Route.visit_pin_mono (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D v : ℝ) : MonotoneOn (visitPinGain S l W D x v) (Set.Iic j) := by
  apply monotoneOn_of_le_succ Set.ordConnected_Iic
  intro i _ _ hi
  change i+1 ≤ j at hi
  change visitPinGain _ _ _ _ _ _ i ≤ visitPinGain _ _ _ _ _ _ i.succ
  unfold visitPinGain
  have hn := hx.visit_pin_self (D:=D) hs (Nat.le_succ i) hi (.inr rfl) W (-v)
  have hp := hx.visit_pin_self (D:=D) hs (Nat.le_succ i) hi (.inr rfl) W v
  linarith only [hn,hp,pathCost_add (fee W id 0) x (Nat.zero_le i) (Nat.le_succ i)]

theorem Route.visit_pin_change (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hab : a ≤ b) (hb : b ≤ j) (hD : x b - x a ≤ D ∨ b = a+1)
    (hy : Route S (x a) (x b) y m) (W : ℝ → ℝ) (v : ℝ) :
    v*|((b-a:ℕ):ℝ)-m| ≤ visitPinGain S l W D x v b - visitPinGain S l W D x v a +
      (pathCost (fee W id 0) y 0 m - pathCost (fee W id 0) x a b) := by
  have h (w : ℝ) := hx.visit_pin_extend hs hab hb hD hy W w
  have hd := h v
  have hu := h (-v)
  rw [fee_path_price] at hd hu
  unfold visitPinGain
  have he := pathCost_add (fee W id 0) x (Nat.zero_le a) hab
  rcases le_total (m:ℝ) ((b-a:ℕ):ℝ) with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith only [he,hd,hx.visit_pin_self hs hab hb hD W (-v)]
  rw [abs_of_nonpos (sub_nonpos.mpr h')]
  linarith only [he,hu,hx.visit_pin_self hs hab hb hD W v]

end OracleCount.GridCone
