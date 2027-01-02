module

public import PseudoRegular.BrownianGrid
public import PseudoRegular.ProgressionGrid
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The two noninitial times in a progression starting at zero. -/
theorem brownian_two_box (h : IsBrownianReal W P) (z : ℝ)
    {b r : ℝ} (hr : 0 < r) (hb : r < b) :
    ∀ᵐ ω ∂P, ∀ u, twoBox (fun ω t => z + W t.toNNReal ω) b r ω u ≠ 0 := by
  let a := fun i : Fin 2 => (i.val + 1 : ℝ) * b
  let d := fun i : Fin 2 => (i.val + 1 : ℝ) * r
  have hp : 0 < b := hr.trans hb
  have ha : ∀ i, 0 < a i := fun i => by unfold a; positivity
  have hd : ∀ i, 0 < d i := fun i => by unfold d; positivity
  have hs : ∀ i j, i < j → a i + d i < a j := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    norm_num [a,d]
    linarith
  filter_upwards [twoGrid.brownian_avoids h z ha hd hs] with ω hw u hu
  apply hw u
  funext i
  have hi := congrFun hu i
  simp only [twoBox,mul_add] at hi
  simpa only [a,d,twoGrid_q,mul_assoc,add_mul] using hi

theorem brownian_four_box (h : IsBrownianReal W P) (z : ℝ)
    {x b r : ℝ} (hx : 0 < x) (hr : 0 < r) (hb : 3*r < b) :
    ∀ᵐ ω ∂P, ∀ u, fourBox (fun ω t => z + W t.toNNReal ω) x b r ω u ≠ 0 := by
  let a := fun i : Fin 4 => x + i.val * b
  let d := fun i : Fin 4 => (1 + i.val : ℝ) * r
  have hp : 0 < b := by linarith
  have ha : ∀ i, 0 < a i := fun i => by unfold a; positivity
  have hd : ∀ i, 0 < d i := fun i => by unfold d; positivity
  have hs : ∀ i j, i < j → a i + d i < a j := by
    intro i j hij
    have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
    unfold a d
    nlinarith
  filter_upwards [fourGrid.brownian_avoids h z ha hd hs] with ω hw u hu
  apply hw u
  funext i
  rw [fourGrid_q,show a i + d i * ((u.1.val + i.val*u.2.val)/(1 + i.val : ℝ)) =
    (x+r*u.1.val) + i.val*(b+r*u.2.val) by unfold a d; field_simp; ring]
  exact congrFun hu i

/-- Almost surely there is no nonconstant four-term arithmetic progression
in a Brownian level set, over the whole nonnegative time axis. -/
theorem brownian_noFour (h : IsBrownianReal W P) (z : ℝ) :
    ∀ᵐ ω ∂P, NoFour {t : ℝ | 0 ≤ t ∧ W t.toNNReal ω = z} := by
  have he := noFour_of_boxes (W := fun ω t => -z + W t.toNNReal ω)
    (fun _ _ hr hb => brownian_two_box h (-z) hr hb)
    (fun _ _ _ hx hr hb => brownian_four_box h (-z) hx hr hb)
  simpa only [neg_add_eq_zero, eq_comm (a := z)] using he

end OracleCount.PseudoRegular
