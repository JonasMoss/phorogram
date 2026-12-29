module
public import GridCounts.StableSlideScale
import Mathlib.Tactic

/-! # Finer endpoint cells for the slide test

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use 2^(96d) shifts and depth 168d in the oscillation test. The additional
depth requires a finer mesh cutoff. The intermediate width covers three
steps and fits inside a quarter of the cell.
-/

open Real Filter
open scoped Topology
namespace OracleCount.GridCone

private theorem fine_depth :
    ∀ᶠ d : ℕ in atTop, 1024*(100*(((168*d:ℕ):ℝ)+1))^2 ≤ (2:ℝ)^(16*d) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/(1024*16900^2)))] with d hd h
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₁ : (d:ℝ)^2 ≤ 1/(1024*16900^2)*2^d := (div_le_iff₀ (by positivity)).mp h
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show d ≤ 16*d by omega))
  push_cast
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 100*(168*(d:ℝ)+1))
    (show 100*(168*(d:ℝ)+1) ≤ 16900*d by linarith only [hd']) 2
  linarith only [h₁,h₂]

public theorem fine_scale {G : ℝ} (hG : 0 < G) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*(16*d))/t^2
      let γ := G/t^6
      let n : ℕ := 2^(96*d)
      let J := 168*d
      ∃ m : ℕ,
        let g := (m:ℝ)*u
        let h := n*g
        let L := 2^(16*d)*h
        0 < g ∧ 1024*(100*((J:ℝ)+1))^2*h ≤ L ∧ 8*h ≤ D ∧ 32*γ < D^2*g ∧
          L*2^(2*J) ≤ 1 ∧ 1/(2^(144*d)*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^(144*d)*t^2) ∧
          3*h ≤ 1/(2^(152*d)*t^2) ∧ 1/(2^(152*d)*t^2) ≤ L/4 ∧ L ≤ 1/t^2 := by
  filter_upwards [slide_scale_general (a:=16) (f:=16) (j:=96) (e:=144) hG (by decide)
    (by decide) (by decide) (by decide),fine_depth,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (3*(64*G+2))] with d hd hdepth hG'
  have h₈ : 3*(64*G+2) ≤ (2:ℝ)^(8*d) :=
    hG'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₄ : 4 ≤ (2:ℝ)^(8*d) := by linarith only [hG,h₈]
  filter_upwards [hd,self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop
    (2^(168*d))] with u h hu ht
  change 0 < u at hu
  intro t D γ n J
  have ht₀ : 0 < t := by unfold t; positivity
  obtain ⟨m,hg,_,hD,hgap,_,hlo,hhi⟩ := h
  rw [Nat.mul_assoc 8 16] at hD hgap
  refine ⟨m,?_⟩
  intro g h L
  have hh : 0 < h := by unfold h n g; positivity
  have hL : 0 < L := by unfold L; positivity
  have hspan : 3*L ≤ 1/(2^(136*d)*t^2) := by
    refine (mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    rw [← mul_div_assoc,show 144*d = 8*d+136*d by omega,pow_add,mul_assoc,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr h₈) (by positivity)
  have hsmall : L ≤ 1/t^2 := by
    refine (show L ≤ 3*L by linarith only [hL]).trans (hspan.trans ?_)
    exact div_le_div_of_nonneg_left one_pos.le (by positivity)
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))
  refine ⟨hg,mul_le_mul_of_nonneg_right hdepth hh.le,hD,hgap,?_,hlo,hhi,?_,?_,hsmall⟩
  · rw [mul_comm 2 J,pow_mul]
    refine (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)).trans ?_
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact pow_le_pow_left₀ (by positivity) ht 2
  · rw [show 152*d = 16*d+136*d by omega,pow_add,mul_assoc,mul_comm (2^(16*d):ℝ),
      ← div_div,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by unfold L; ring)) hspan
  · refine le_trans ?_ (div_le_div_of_nonneg_right hlo (by norm_num : (0:ℝ) ≤ 4))
    rw [div_div,show 152*d = 144*d+8*d by omega,pow_add,mul_right_comm (2^(144*d):ℝ)]
    exact div_le_div_of_nonneg_left one_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left h₄ (by positivity))

end OracleCount.GridCone
