module
public import GridCounts.StableCellLimit
public import GridCounts.StableCellOsc
import Mathlib.Tactic

/-! # Excluding occupied cells with large oscillations

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use a threshold linear in the dyadic index. This makes the single-cell
test rare enough to control the count over all nearly optimal routes.
-/

open MeasureTheory Real Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem slide_exp (J : ℕ) :
    2*exp (1-20*((J:ℝ)+1)) ≤ (1/8:ℝ)^(2*J+2) := by
  have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have h₈ : 8 ≤ exp 7 := by linarith only [add_one_le_exp 7]
  refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine le_trans (b := exp (((2*J+2:ℕ):ℝ)*(-7))) ?_ ?_
  · apply exp_le_exp.mpr
    push_cast
    linarith
  rw [exp_natCast_mul,exp_neg,← one_div]
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) h₈) _

theorem stable_slide_noise {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      (k:ℝ)*u ≤ R → ∀ L : ℝ, 0 < L → ∀ J : ℕ, L*2^(2*J) ≤ 1 →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
            (((occupiedCells L x j).filter fun i : ℕ =>
              cellOsc u (i*L) L (20*((J:ℝ)+1)) (linePath w)).card:ℝ) ≤ K/(2^J*√L) := by
  obtain ⟨K,hK,h⟩ := stable_cell_select hR hq
  refine ⟨K,hK,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu
  change 0 < u at hu
  intro k hk hl hr L hL J hJ
  let r := 20*((J:ℝ)+1)
  let Q (i : ℕ) := {W | cellOsc u (i*L) L r W}
  have he (i : ℕ) (w : Path × Path) : w ∈ cellEvent 0 L Q i ↔ cellOsc u (i*L) L r (linePath w) := by
    change cellOsc u (i*L) L r (slopeTrace (0+i*L) (0+((i:ℝ)+1)*L) w) ↔ _
    rw [zero_add,zero_add,add_one_mul]
    exact cellOsc_trace le_rfl le_rfl w
  have hs : cellSmall 0 L J Q := by
    refine ⟨fun _ => cellOsc_measurable hu _ _ _,fun i => ?_⟩
    rw [show cellEvent 0 L Q i = {w | cellOsc u (i*L) L r (linePath w)} from Set.ext (he i)]
    exact (cellOsc_bound hu hL _ r).trans (slide_exp J)
  obtain ⟨E,hE,h'⟩ := h k hk hl hr L hL J hJ 0 Q hs
  refine ⟨E,hE,?_⟩
  intro w hw x j hx
  exact h' w hw hx _ (filter_subset _ _) fun i hi => (he i w).mpr (mem_filter.mp hi).2

end OracleCount.GridCone
