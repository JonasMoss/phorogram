module
public import GridCounts.StableSlideScale
import Mathlib.Tactic

/-! # Finer endpoint cells for the slide test

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use 2^(82d) shifts, 2^(2d) steps per cell and depth 168d
in the oscillation test. The intermediate width covers three
steps and fits inside a quarter of the cell.
-/

open Real Filter
open scoped Topology
namespace OracleCount.GridCone

public theorem fine_scale {G : ℝ} (hG : 0 < G) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*(16*d))/t^2
      let γ := G/t^6
      let n : ℕ := 2^(82*d)
      let J := 168*d
      ∃ m : ℕ,
        let g := (m:ℝ)*u
        let h := n*g
        let L := 2^(2*d)*h
        0 < g ∧ 1024*(100*((J:ℝ)+1))^2*h ≤ L ∧ 8*h ≤ D ∧ 32*γ < D^2*g ∧
          L*2^(2*J) ≤ 1 ∧ 1/(2^(172*d)*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^(172*d)*t^2) ∧
          3*h ≤ 1/(2^(173*d)*t^2) ∧ 1/(2^(173*d)*t^2) ≤ L/4 ∧ L ≤ 1/t^2 := by
  filter_upwards [slide_scale_general (a:=16) (f:=2) (j:=82) (e:=172) hG (by decide)
    (by decide) 168 (by decide),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (3*(64*G+2))] with d hd hG'
  have h₄ : 4 ≤ (2:ℝ)^d := by linarith only [hG,hG']
  filter_upwards [hd,self_mem_nhdsWithin] with u h hu
  change 0 < u at hu
  intro t D γ n J
  have ht₀ : 0 < t := by unfold t; positivity
  obtain ⟨m,hg,hdepth,hD,hgap,hJ,hlo,hhi⟩ := h
  rw [Nat.mul_assoc 8 16] at hD hgap
  refine ⟨m,?_⟩
  intro g h L
  have hh : 0 < h := by unfold h n g; positivity
  have hL : 0 < L := by unfold L; positivity
  have hspan : 3*L ≤ 1/(2^(171*d)*t^2) := by
    refine (mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    rw [← mul_div_assoc,show 172*d = d+171*d by omega,pow_add,mul_assoc,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hG') (by positivity)
  have hsmall : L ≤ 1/t^2 := by
    refine (show L ≤ 3*L by linarith only [hL]).trans (hspan.trans ?_)
    exact div_le_div_of_nonneg_left one_pos.le (by positivity)
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))
  refine ⟨hg,hdepth,hD,hgap,hJ,hlo,hhi,?_,?_,hsmall⟩
  · rw [show 173*d = 2*d+171*d by omega,pow_add,mul_assoc,mul_comm (2^(2*d):ℝ),
      ← div_div,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by unfold L; ring)) hspan
  · refine le_trans ?_ (div_le_div_of_nonneg_right hlo (by norm_num : (0:ℝ) ≤ 4))
    rw [div_div,show 173*d = 172*d+d by omega,pow_add,mul_right_comm (2^(172*d):ℝ)]
    exact div_le_div_of_nonneg_left one_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left h₄ (by positivity))

end OracleCount.GridCone
