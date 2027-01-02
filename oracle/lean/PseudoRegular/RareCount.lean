module

public import PseudoRegular.RareScale
import Mathlib.Tactic

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- A single integrable bound works simultaneously over all group choices,
including choices made after observing the Gaussian path. -/
theorem rare_count : RareCount := by
  obtain ⟨C,hc,h⟩ := charge_scale
  refine ⟨1+2*C,by positivity,fun δ hd m hm => ?_⟩
  obtain ⟨N,hN⟩ := rare_scales hd
  choose F hf using fun j : ℕ => h δ m hd hm ((1/2:ℝ)^j) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  let G := Charge.sum m (Finset.range N) (f := fun j => C*(m*δ)*(1/2:ℝ)^j) F
  refine ⟨fun g => m*δ + G.val g m,(integrable_const _).add G.int,?_,?_⟩
  · rw [integral_add (integrable_const _) G.int, integral_const,probReal_univ,one_smul]
    have hsum : ∑ j ∈ Finset.range N, (1/2:ℝ)^j ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
      rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]
      linarith [show 0 ≤ (1/2:ℝ)^N by positivity]
    have hb := mul_le_mul_of_nonneg_left hsum (show 0 ≤ C*(m*δ) by positivity)
    rw [Finset.mul_sum] at hb
    linarith only [G.bound,hb]
  refine ae_of_all _ fun g => ⟨fun i => i*δ + G.val g i,?_,?_,?_⟩
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hd.le) (G.mono g hij)
  · exact sub_le_self _ (add_nonneg (by positivity) (G.nonneg g 0))
  intro i w d hw hp hj hr
  have hij := Nat.le_add_right i (6*d*w)
  have hlen : (↑(i+6*d*w):ℝ)*δ = i*δ + 6*((↑(d*w):ℝ)*δ) := by push_cast; ring
  dsimp only
  rw [hlen]
  rcases lt_or_ge ((↑(d*w):ℝ)*δ) 1 with hsmall|hbig
  · have hδ : δ ≤ (↑(d*w):ℝ)*δ :=
      le_mul_of_one_le_left hd.le (by exact_mod_cast Nat.mul_pos hp hw)
    obtain ⟨j,hj',hlo,hhi⟩ := hN _ hδ hsmall
    have hh : G.val g i + 1 ≤ G.val g (i+6*d*w) :=
      Charge.step (f := fun j => C*(m*δ)*(1/2:ℝ)^j) F hj' hij (hf j g i w d hw hp hj hr hlo hhi)
    linarith
  · linarith [G.mono g hij]

theorem six_comparison : SixComparison := six_of_rare_count rare_count

end OracleCount.PseudoRegular
