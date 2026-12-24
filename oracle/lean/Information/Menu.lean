module

public import Information.Concentration
import Mathlib.Tactic.FieldSimp

/-! Uniform lower-tail control for a finite menu. No independence between candidates is needed. -/
open MeasureTheory
namespace OracleCount.Information

/-- A score with bounded coordinate differences cannot often beat the common
lower bound on its expectation, even with samplewise choice from a finite menu. -/
public theorem menu_lower_tail {Y : Type*} {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {S : (Fin n → ℝ) → Y → ℝ} {B d a u : ℝ} (menu : Finset Y)
    (hf : ∀ y ∈ menu, Measurable (fun x => S x y))
    (hb : ∀ y ∈ menu, ∀ x, |S x y| ≤ B) (hd : 0 ≤ d)
    (hl : ∀ y ∈ menu, ∀ (i : Fin n) (x x' : Fin n → ℝ),
      (∀ j, j ≠ i → x j = x' j) → |S x y - S x' y| ≤ d)
    (ha : ∀ y ∈ menu, a ≤ ∫ x, S x y ∂Measure.pi (fun _ : Fin n => P))
    (hu : 0 ≤ u) :
    (Measure.pi (fun _ : Fin n => P)).real {x | ∃ y ∈ menu, S x y ≤ a - u} ≤
      menu.card * Real.exp (-2*u^2 / (n*d^2)) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let E := fun y => {x | S x y ≤ a - u}
  have hset : {x | ∃ y ∈ menu, S x y ≤ a - u} = ⋃ y ∈ menu, E y := by
    ext x
    simp [E]
  rw [hset]
  refine (measureReal_biUnion_finset_le (μ := Q) menu E).trans ?_
  have h (y) (hy : y ∈ menu) : Q.real (E y) ≤ Real.exp (-2*u^2 / (n*d^2)) := by
    apply le_trans _ (lower_tail (P := P) (hf y hy) (hb y hy) hd (hl y hy) hu)
    refine measureReal_mono ?_
    intro x hx
    exact le_trans hx (sub_le_sub (ha y hy) le_rfl)
  simpa using Finset.sum_le_sum h

open Filter
open scoped Topology

/-- The menu probability vanishes when the logarithmic menu rate is below
the large-deviation exponent. This includes subexponential menus. -/
public theorem menu_tail_tendsto {p m : ℕ → ℝ} {card : ℕ → ℕ} {u c r : ℝ}
    (hm : Tendsto m atTop atTop) (hcube : ∀ n, m n ^ 3 = (n : ℝ))
    (hc : 0 < c) (hr : r < 2 * u^2 / c^2)
    (hcard : ∀ᶠ n in atTop, Real.log (card n : ℝ) ≤ r * m n)
    (hp : ∀ n, 0 ≤ p n)
    (htail : ∀ᶠ n in atTop,
      p n ≤ card n * Real.exp (-2*u^2 / ((n:ℝ)*(c / m n ^ 2)^2))) :
    Tendsto p atTop (𝓝 0) := by
  have hlim := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (hm.const_mul_atTop (sub_pos.mpr hr)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Filter.Eventually.of_forall hp) ?_
  filter_upwards [htail, hcard, hm.eventually (eventually_gt_atTop 0)] with n ht hk hn
  have hcard' : (card n : ℝ) ≤ Real.exp (r * m n) := by
    by_cases hz : card n = 0
    · simpa [hz] using (Real.exp_pos (r * m n)).le
    exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hz)).mp hk
  apply ht.trans
  apply (mul_le_mul_of_nonneg_right hcard' (Real.exp_pos _).le).trans
  simp only [Function.comp_apply]
  rw [← Real.exp_add, ← hcube n]
  exact le_of_eq (by congr 1; field_simp; ring)
end OracleCount.Information
