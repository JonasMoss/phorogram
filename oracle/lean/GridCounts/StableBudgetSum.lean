module
public import GridCounts.StableBudgetLog
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Summing expected long-bin counts over scales

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. The expectation bound at dyadic threshold 2ʳ/t² decays
as 2^(-r/2). Thus all logarithmic width charges can be covered
with one integrable random variable, uniformly over paths.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real MeasureTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical

private theorem budget_geom (K : ℕ) {t C : ℝ} (ht : 0 < t) (hC : 0 < C) :
    (∑ r ∈ Finset.range K, C/√((2:ℝ)^r/t^2)) ≤ 4*C*t := by
  have hq : 1/√2 ≤ (3/4:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show (4/3:ℝ) ≤ √2 from le_sqrt_of_sq_le (by norm_num)]
  have h (r : ℕ) : C/√((2:ℝ)^r/t^2) ≤ C*t*(3/4)^r := by
    have he : √((2:ℝ)^r) = (√2)^r := by
      rw [← sqrt_sq (show 0 ≤ (√2:ℝ)^r by positivity),pow_right_comm,sq_sqrt (by norm_num)]
    rw [sqrt_div (by positivity),sqrt_sq ht.le,he,div_div_eq_mul_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hq r) (by positivity : 0 ≤ C*t))
    rw [div_pow,one_pow,mul_one_div]
  have hs : (∑ r ∈ Finset.range K, (3/4:ℝ)^r) ≤ 4 := by
    rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
    linarith only [show 0 ≤ (3/4:ℝ)^K by positivity]
  refine le_trans (Finset.sum_le_sum fun r _ => h r) ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*t)).trans_eq (by ring)

theorem stable_budget_of_width {R : ℝ}
    (hw : ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∀ b : ℝ, 0 < b → b ≤ R →
        ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧ (∫ p, V p ∂lineLaw) ≤ C / √b ∧
          ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
            turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
            ((longBins x j b).card:ℝ) ≤ V p) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧
        (∫ p, V p ∂lineLaw) ≤ C * (1/u)^((1:ℝ)/5) ∧
        ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
          markBudget ((1/u)^((1:ℝ)/5)) x j ≤ 2*j+V p := by
  obtain ⟨C,hC,h⟩ := hw
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u hw hu k hk hku
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨K,hK,hk'⟩ := visit_last_scale (show 0 < 1/t^2 by positivity) R
  simp only [mul_one_div] at hK hk'
  choose! U hi he ha using fun r hr =>
    hw k hk hku ((2:ℝ)^r/t^2) (by positivity) (hk' r hr).le
  have hU (r) (hr : r ∈ Finset.range K) := hi r (Finset.mem_range.mp hr)
  refine ⟨fun p => ∑ r ∈ Finset.range K, U r p,integrable_finsetSum _ hU,?_,?_⟩
  · rw [integral_finsetSum _ hU]
    exact (Finset.sum_le_sum fun r hr => he r (Finset.mem_range.mp hr)).trans (budget_geom K ht hC)
  have hall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun hr => ha r hr
  filter_upwards [hall] with p hp
  refine ⟨Finset.sum_nonneg fun r hr => (hp r (Finset.mem_range.mp hr)).1,?_⟩
  intro x j hx
  refine (markBudget_dyadic hx.1 ht (by rw [mul_comm]; exact hku) hK).trans ?_
  exact add_le_add le_rfl (Finset.sum_le_sum fun r hr =>
    (hp r (Finset.mem_range.mp hr)).2 hx)

end OracleCount.GridCone
