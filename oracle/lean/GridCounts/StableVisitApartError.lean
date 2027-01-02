module
public import GridCounts.StableVisitApart
public import GridCounts.StableVisitHeavy
import Mathlib.Tactic

/-! # Count error outside disjoint candidate regions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On a sufficiently separated block, the strip conclusion can only fail
when the total load is large. Treat this case by clipping.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitSeparate (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D K : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  visitWeight b P r x j y m i ≤ K ∧ visitApart b P r W D x j y m i

def visitApartError (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D K : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) (I : Finset ℕ) :=
  ∑ i ∈ I with ¬visitSeparate b P r W D K x j y m i,
    |visitLoad b P r y m i - visitLoad b P r x j i|

theorem Route.visit_apart_error {S : Set ℝ} {L D h b K v : ℝ} {W : ℝ → ℝ}
    {x y : ℕ → ℝ} {j m P r : ℕ} (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (ox : BestPath S (fee W id 0) x j) (oy : BestPath S (fee W id v) y m)
    (hb : 0 < b) (hP : 0 < P) (hD : P*b ≤ D)
    (hv : K*|v| ≤ D^3) (hh : 8*D^2 ≤ h) (I : Finset ℕ) :
    visitApartError b P r W D K x j y m I ≤
      visitOrderedError b P r W h 1 x j y m I +
        ∑ i ∈ I with K < visitWeight b P r x j y m i, visitWeight b P r x j y m i := by
  unfold visitApartError visitOrderedError
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ : 0 ≤ visitLoad b P r x j i := Nat.cast_nonneg _
  have h₂ : 0 ≤ visitLoad b P r y m i := Nat.cast_nonneg _
  by_cases h' : K < visitWeight b P r x j y m i
  · rw [ite_eq_left h']
    refine le_add_of_nonneg_of_le (ite_nonneg (abs_nonneg _) le_rfl) ?_
    unfold visitWeight
    split
    · rw [abs_le]; constructor <;> linarith only [h₁,h₂]
    exact add_nonneg h₁ h₂
  rw [ite_eq_right h',add_zero]
  by_cases ho : visitOrdered b P r W h 1 x j y m i
  · have hs : visitSeparate b P r W D K x j y m i :=
      ⟨le_of_not_gt h',hx.visit_apart hy ox oy hb hP one_pos hD hv hh ho.1 (le_of_not_gt h')⟩
    rw [ite_eq_right (not_not.mpr hs),ite_eq_right (not_not.mpr ho)]
  rw [ite_eq_left ho]
  split
  · exact le_rfl
  exact abs_nonneg _

theorem visit_tube_price {t u Q K β : ℝ} (hu : 0 < u) (ht : 0 < t)
    (ht' : t = (1/u)^((1:ℝ)/5)) (hK : 0 < K) (hβ : |β| ≤ Q^3/K) :
    K*|linePrice u β| ≤ (Q/t^2)^3 := by
  obtain ⟨ht₁,ht₂,_⟩ := jump_units hu ht'
  have hw : (u^3)^((2:ℝ)/5) = 1/t^6 := by
    apply (eq_div_iff (by positivity)).mpr
    rw [← ht₂] at ht₁
    convert ht₁ using 1
    ring
  rw [linePrice,hw,abs_mul,abs_of_pos (by positivity : 0 < 1/t^6),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' hK).mp hβ)
    (by positivity : 0 ≤ 1/t^6)).trans_eq ?_
  ring

end OracleCount.GridCone
