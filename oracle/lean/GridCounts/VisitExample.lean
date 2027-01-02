module
public import GridCounts.VisitLength
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # Count moments on an integer grid

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i).
The integer grid from the example for Lemma 1 also satisfies the
stronger growth assumption. Take the density f(x) = 1/2 + x.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

def visitGrid (n : ℕ) : ℝ := ⌊cubeTime n ^ 2⌋₊

theorem integer_sample_small :
    (fun n => (visitGrid n/cubeTime n)^((4:ℝ)/5)*log (visitGrid n/cubeTime n))
      =o[atTop] cubeTime := by
  let L := fun n => visitGrid n/cubeTime n
  have hl : Tendsto L atTop atTop := integer_sample_regime.fine
  have h := (isBigO_refl (fun n => L n ^ ((4:ℝ)/5)) atTop).mul_isLittleO
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp_tendsto hl)
  refine h.trans_isBigO (isBigO_iff.mpr ⟨1,?_⟩)
  filter_upwards [hl.eventually (eventually_gt_atTop 0),integer_sample_regime.root]
    with n hn ht
  change ‖L n ^ ((4:ℝ)/5) * L n ^ ((1:ℝ)/5)‖ ≤ 1 * ‖cubeTime n‖
  rw [← rpow_add hn,show (4:ℝ)/5+1/5 = 1 by norm_num,rpow_one,one_mul,
    norm_of_nonneg hn.le,norm_of_nonneg ht.le]
  exact (div_le_iff₀ ht).mpr ((Nat.floor_le (sq_nonneg (cubeTime n))).trans_eq (sq _))

theorem linear_count_interval :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a L U : ℝ}, 0 ≤ L → L ≤ U → U ≤ 1 →
      (∫ z, visitMax n (cubeTime n) (visitGrid n) a L U 1 1 z ^ 2 ∂iidLaw linearLaw n) ≤
        ((1 + cubeTime n*(U-L))*(C*(visitGrid n/cubeTime n)^((1:ℝ)/5)))^2 := by
  have : IsProbabilityMeasure (densLaw density) := inferInstanceAs (IsProbabilityMeasure linearLaw)
  obtain ⟨C,hC,h⟩ := sample_count_interval (f := density) (by unfold density; fun_prop)
    (fun x hx => by unfold density; linarith [hx.1]) integer_sample_regime integer_sample_small
    zero_le_one zero_le_one zero_le_one
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro a L U hL hlu hU
  have hs : BoundedSlope L U 1 density := by
    refine ⟨zero_le_one,by unfold density; fun_prop,by unfold density; fun_prop,?_⟩
    intro x _
    have hd : HasDerivAt density 1 x := (hasDerivAt_id' x).const_add _
    rw [hd.deriv,abs_one]
  exact (hn (a := a) hL hlu hU hs).2

end OracleCount.GridCone
