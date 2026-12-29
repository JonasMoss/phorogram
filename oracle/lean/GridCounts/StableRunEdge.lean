module
public import GridCounts.StableParabola
public import GridCounts.StableCrossAlgebra
import Mathlib.Tactic

/-! # Slope cost on one edge of a refinement

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Retain the full squared increment before folding the\npath at the chord. The folded increment is bounded by the absolute\noriginal increment, leaving a square comparing two absolute slopes.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {a b p q : ℝ}

private theorem run_identity (W : ℝ → ℝ) (a b : ℝ) (hpq : p < q) :
    let h := (a+b-p-q)/2
    fee W id 0 p q - (splitPotential W a b q - splitPotential W a b p) =
      (q-p)*((edgeSlope W p q - edgeSlope W a b)^2 + h^2 +
        splitSurplus W a b p + splitSurplus W a b q) -
      2*h*(|W q - splitChord W q a b| - |W p - splitChord W p a b|) := by
  have hd := sub_pos.mpr hpq
  rw [fee,energy,targetBias_id hpq]
  unfold splitPotential splitSurplus splitRadius edgeSlope
  dsimp only
  generalize (W b - W a)/(b-a) = m
  field_simp
  ring

theorem run_edge (W : ℝ → ℝ) (a b : ℝ) (hpq : p < q) :
    (q-p)*((|edgeSlope W p q - edgeSlope W a b| - |(a+b-p-q)/2|)^2 +
      splitSurplus W a b p + splitSurplus W a b q) ≤
      fee W id 0 p q - (splitPotential W a b q - splitPotential W a b p) := by
  let h := (a+b-p-q)/2
  let D := |W q - splitChord W q a b| - |W p - splitChord W p a b|
  let v := edgeSlope W p q - edgeSlope W a b
  have hd := sub_pos.mpr hpq
  have he : W q - splitChord W q a b - (W p - splitChord W p a b) = (q-p)*v := by
    unfold v edgeSlope splitChord
    rw [mul_sub (q-p),mul_div_cancel₀ _ hd.ne']
    ring
  have hf : |D| ≤ (q-p)*|v| := by
    have ha := abs_abs_sub_abs_le_abs_sub (W q - splitChord W q a b) (W p - splitChord W p a b)
    rwa [he,abs_mul,abs_of_pos hd] at ha
  have hu : h*D ≤ |h| * ((q-p)*|v|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
  rw [run_identity W a b hpq]
  change (q-p)*((|v| - |h|)^2 + _ + _) ≤ (q-p)*(v^2 + h^2 + _ + _) - 2*h*D
  rw [sub_sq,sq_abs,sq_abs]
  linarith only [hu]

end OracleCount.GridCone
