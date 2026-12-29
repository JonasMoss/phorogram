module
public import GridCounts.StableCharge
import Mathlib.Tactic

/-! # Uniform Gaussian cutoff on short split intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At the split height scale t⁻⁴, use the increment cutoff (20At)⁻¹.
The fourth-moment remainder can be summed over all grid sites.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u t A η C : ℝ} {k : ℕ}

theorem stable_cutoff (hA : 0 < A) (_hu : 0 < u) (ht : 1 ≤ t) (h5 : u*t^5 = 1)
    (ha : 40*A^2 ≤ t) :
    10*(A/t^4)*(1/(20*A*t)) + 20*(A/t^4)^2 ≤ u := by
  have ht' := zero_lt_one.trans_le ht
  have h1 := ha.trans (le_self_pow₀ ht (by decide : 3 ≠ 0))
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr h5]
  field_simp
  linarith only [h1]

theorem stable_gaussian_tail (hA : 0 < A) (hu : 0 < u) (ht : 1 ≤ t) (h5 : u*t^5 = 1)
    (hk : 0 < k) :
    ((k:ℝ)+1)*(32*u^2/(1/(20*A*t))^4) ≤
      64*(20*A)^4/t^2 * ((k:ℝ)*u) * t := by
  have ht' := zero_lt_one.trans_le ht
  have hc : (k:ℝ)+1 ≤ 2*k := by linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr h5]
  field_simp
  ring

theorem stable_scale (hA : 0 < A) (hu : 0 < u) (ht : 1 ≤ t) (h5 : u*t^5 = 1)
    (hk : 0 < k) (hη : 0 ≤ η) {E F : ℝ → Set (Path × Path)}
    (hc : ∑ z ∈ stableGrid k hu, lineLaw.real (F z) ≤ C*((k:ℝ)*u)*t)
    (he : ∀ z, lineLaw.real (E z) ≤ exp 1 * η * lineLaw.real (F z) +
      32*u^2/(1/(20*A*t))^4) :
    ∑ z ∈ stableGrid k hu, lineLaw.real (E z) ≤
      (exp 1*C*η + 64*(20*A)^4/t^2)*((k:ℝ)*u)*t := by
  have ht' := zero_lt_one.trans_le ht
  refine (Finset.sum_le_sum (s := stableGrid k hu) fun z _ => he z).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have hp := mul_le_mul_of_nonneg_left hc (show 0 ≤ exp 1 * η by positivity)
  have hq := (mul_le_mul_of_nonneg_right (stableGrid_card k hu)
    (show 0 ≤ 32*u^2/(1/(20*A*t))^4 by positivity)).trans
      (stable_gaussian_tail hA hu ht h5 hk)
  exact (add_le_add hp hq).trans_eq (by ring)

theorem stable_large_scale :
    Tendsto (fun u : ℝ => (1/u)^((1:ℝ)/5)) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun u : ℝ => 1/u) (𝓝[>] 0) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp ht

end OracleCount.GridCone
