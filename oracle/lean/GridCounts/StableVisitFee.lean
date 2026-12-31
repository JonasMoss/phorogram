module
public import GridCounts.StableVisitFar
public import GridCounts.StableScalePair
import Mathlib.Tactic

/-! # Changing the set of priced starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge a bin only when its left endpoint lies in the chosen set.
A cover by the priced set of the neighborhoods of the optimal knots
allows the price to be restored at low cost on any near minimizer.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitFee (W : ℝ → ℝ) (P : Set ℝ) (v a b : ℝ) :=
  fee W id 0 a b + if a ∈ P then v else 0

def visitCover (P : Set ℝ) (D : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ∀ z : ℝ, ∀ i ≤ j, |z-x i| ≤ 3*D → z ∈ P

variable {P : Set ℝ} {v u L D r g : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem visitFee_cost (W : ℝ → ℝ) (P : Set ℝ) (v : ℝ) (y : ℕ → ℝ) (m : ℕ) :
    pathCost (fee W id v) y 0 m = pathCost (visitFee W P v) y 0 m +
      ((range m).filter fun i => y i ∉ P).card * v := by
  have h : pathCost (fee W id v) y 0 m = pathCost (visitFee W P v) y 0 m +
      ∑ i ∈ range m, if y i ∉ P then v else 0 := by
    unfold pathCost
    rw [Nat.Ico_zero_eq_range,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : y i ∈ P <;> simp [visitFee,fee,hi]
  rwa [← sum_filter,sum_const,nsmul_eq_mul] at h

theorem visitCover.outside (hp : visitCover P D x j)
    (hx : Route (latticeSites 0 u) 0 L x j) (ho : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (y : ℕ → ℝ) (m : ℕ) :
    ((range m).filter fun i => y i ∉ P).card ≤ (farVisitKnots u L D W y m).card := by
  refine card_le_card fun i hi => ?_
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,x,j,hx,ho,fun s hs => lt_of_not_ge fun h => hn (hp _ _ hs h)⟩

theorem visitFee_restore (hu : 0 < u) (hv : 0 ≤ v)
    (hx : Route (latticeSites 0 u) 0 L x j) (ho : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hp : visitCover P D x j)
    (hf : ∀ ⦃z : ℕ → ℝ⦄ ⦃l : ℕ⦄, turnNear (latticeSites 0 u) 0 L g W z l →
      ((farVisitKnots u L D W z l).card:ℝ) ≤ r)
    (hy : Route (latticeSites 0 u) 0 L y m)
    (hb : BestPath (latticeSites 0 u) (visitFee W P v) y m)
    (hj : (j:ℝ)*v ≤ g) :
    pathCost (fee W id v) y 0 m ≤ segmentValue (latticeSites 0 u) 0 L (fee W id v) + r*v := by
  have hs := sampleSites_finite 0 0 L hu
  have hc (z : ℕ → ℝ) (l : ℕ) : pathCost (visitFee W P v) z 0 l ≤ pathCost (fee W id v) z 0 l :=
    (le_add_of_nonneg_right (by positivity)).trans_eq (visitFee_cost W P v z l).symm
  have hnear : turnNear (latticeSites 0 u) 0 L g W y m := by
    have h₁ : pathCost (fee W id 0) y 0 m ≤ pathCost (visitFee W P v) y 0 m :=
      sum_le_sum fun i _ => le_add_of_nonneg_right (by split <;> simp [hv])
    refine ⟨hy,h₁.trans ((hb.best x j (hx.left.trans hy.left.symm)
      (hx.right.trans hy.right.symm) hx.mem hx.inc).trans ((hc x j).trans ?_))⟩
    rw [fee_path_price,hx.optimum_cost hs ho]
    exact add_le_add le_rfl hj
  obtain ⟨z,l,hz,_,he⟩ := mem_routeCosts.mp (hy.minimum (P:=fun _ _ => True)
    trivial hs (fee W id v)).1
  rw [visitFee_cost]
  exact add_le_add ((hb.best z l (hz.left.trans hy.left.symm)
    (hz.right.trans hy.right.symm) hz.mem hz.inc).trans ((hc z l).trans_eq he))
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hp.outside hx ho y m)).trans
      (hf hnear)) hv)

theorem visitFee_restore_neg (hu : 0 < u) (hv : 0 ≤ v)
    (hx : Route (latticeSites 0 u) 0 L x j) (ho : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hp : visitCover P D x j)
    {z : ℕ → ℝ} {l : ℕ} (hz : Route (latticeSites 0 u) 0 L z l)
    (hz' : BestPath (latticeSites 0 u) (fee W id (-v)) z l)
    (hf : ((farVisitKnots u L D W z l).card:ℝ) ≤ r)
    (hy : Route (latticeSites 0 u) 0 L y m)
    (hb : BestPath (latticeSites 0 u) (visitFee W P (-v)) y m) :
    pathCost (fee W id (-v)) y 0 m ≤ segmentValue (latticeSites 0 u) 0 L (fee W id (-v)) + r*v := by
  have he := hb.best z l (hz.left.trans hy.left.symm) (hz.right.trans hy.right.symm) hz.mem hz.inc
  rw [← hz.optimum_cost (sampleSites_finite 0 0 L hu) hz',visitFee_cost,visitFee_cost W P _ z]
  have hd := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hp.outside hx ho z l)).trans hf) hv
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (neg_nonpos.mpr hv))).trans (he.trans (by linarith only [hd]))

end OracleCount.GridCone
