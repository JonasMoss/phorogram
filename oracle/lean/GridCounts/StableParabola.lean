module
public import GridCounts.StableSiteFiber
import Mathlib.Tactic

/-! # Cost of refining an optimal edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two parabolas at which a split breaks even supply an exact
telescoping term. Folding the path at the chord can only decrease
its squared increments. The remaining cost controls the height above
the parabolas and the energy of that height.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

/-- Signed distance from the nearest break-even height, positive
outside the interval where insertion is profitable. -/
def splitSurplus (W : ℝ → ℝ) (a b p : ℝ) :=
  |W p - splitChord W p a b| - splitRadius p a b

def splitPotential (W : ℝ → ℝ) (a b p : ℝ) :=
  let v := (W b - W a)/(b-a)
  let z := (a+b)/2-p
  2*v*W p - v^2*p - z^3/3 + 2*z*splitSurplus W a b p

variable {W : ℝ → ℝ} {a b p q : ℝ}

private theorem fold_sq (x y : ℝ) : (|y|-|x|)^2 ≤ (y-x)^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub y x) 2

theorem splitPotential_edge (W : ℝ → ℝ) (a b : ℝ) (hpq : p < q) :
    splitPotential W a b q - splitPotential W a b p +
      (q-p)*(splitSurplus W a b p + splitSurplus W a b q) +
      (splitSurplus W a b q - splitSurplus W a b p)^2/(q-p) ≤ fee W id 0 p q := by
  let v := (W b - W a)/(b-a)
  have h := fold_sq (W p - splitChord W p a b) (W q - splitChord W q a b)
  have he : W q - splitChord W q a b - (W p - splitChord W p a b) =
      W q - W p - v*(q-p) := by unfold splitChord v; ring
  rw [he] at h
  have hd := sub_pos.mpr hpq
  have hh := div_le_div_of_nonneg_right h hd.le
  rw [fee,energy,targetBias_id hpq,add_zero]
  unfold splitPotential splitSurplus splitRadius
  dsimp only
  apply le_of_sub_nonneg
  convert sub_nonneg.mpr hh using 1
  unfold v
  generalize (W b - W a)/(b-a) = m
  field_simp
  ring

theorem splitPotential_ends (W : ℝ → ℝ) (hab : a < b) :
    splitPotential W a b b - splitPotential W a b a = fee W id 0 a b := by
  have hd := sub_pos.mpr hab
  have hl : splitSurplus W a b a = 0 := by simp [splitSurplus,splitRadius,splitChord]
  have hr : splitSurplus W a b b = 0 := by
    simp [splitSurplus,splitRadius,splitChord,div_self hd.ne']
  simp only [splitPotential,hr,hl,fee,energy,targetBias_id hab]
  field_simp
  ring

theorem splitSurplus_path {x : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j) (W : ℝ → ℝ)
    (hx : ∀ k ∈ Finset.Ico i j, x k < x (k+1)) (hi : x i = a) (hj : x j = b) (hab : a < b) :
    (∑ k ∈ Finset.Ico i j,
      ((x (k+1)-x k)*(splitSurplus W a b (x k) + splitSurplus W a b (x (k+1))) +
        (splitSurplus W a b (x (k+1)) - splitSurplus W a b (x k))^2/(x (k+1)-x k))) ≤
      pathCost (fee W id 0) x i j - fee W id 0 a b := by
  have h := Finset.sum_le_sum (s := Finset.Ico i j) fun k hk =>
    splitPotential_edge W a b (hx k hk)
  simp_rw [add_assoc (splitPotential _ _ _ _ - _)] at h
  rw [Finset.sum_add_distrib,Finset.sum_Ico_sub (fun k => splitPotential W a b (x k)) hij,
    hj,hi,splitPotential_ends W hab] at h
  exact le_sub_iff_add_le'.mpr h

end OracleCount.GridCone
