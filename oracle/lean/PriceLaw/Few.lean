module

public import EdgePlaces.BinsEnd
import Mathlib.Tactic

/-! # The exact order of G(l) - O for many bins, and of the number of bins needed

If Q is finite and `PriceLaw c` holds, then l^5 (G(l) - O) tends to 5^5/6^6 (c Q)^6 (`few_limit`, from
`bins_law_end`), and the number of bins needed for the tolerance δ is 5/6^{6/5} (c Q)^{6/5} δ^{-1/5}
(`needed_limit`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open GeneralPilot SharpRisk Budget Tolerance

variable {f : ℝ → ℝ} {c : ℝ}

/-- **Few bins, the exact limit.** If P(s) - P(0) is about c s^{5/6} and Q is finite, then the loss
constant G(l) with l n^{1/3} bins exceeds the constant O of the oracle by about
5^5/6^6 c^6 Q^6 l^{-5}. -/
theorem few_limit (hP : PriceLaw c) (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) : Tendsto (fun l : ℝ => l^5 * (budgetG f l - oracleC f)) atTop
      (𝓝 (5^5/6^6 * c^6 * (budgetQ f).toReal^6)) := by
  rw [← EdgePlaces.edgeInt_five h] at hQ ⊢
  exact (EdgePlaces.bins_law_end hP h (by push Not; exact hne)).1 hQ

/-- **The number of bins for a small tolerance**, the exact limit. Here n^{1/3} `needL f δ` bins are
needed for a loss within δ n^{-2/3} of the least loss (`needed_sure`). -/
theorem needed_limit (hP : PriceLaw c) (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) : Tendsto (fun δ : ℝ => δ^(1/5:ℝ) * needL f δ) (𝓝[>] 0)
      (𝓝 (5/6^(6/5:ℝ) * (c * (budgetQ f).toReal)^(6/5:ℝ))) := by
  have hq : 0 ≤ c * (budgetQ f).toReal := mul_nonneg hP.pos.le ENNReal.toReal_nonneg
  have h1 := ((few_limit hP h hne hQ).comp (needL_top h hne)).rpow_const
    (p := 1/5) (Or.inr (by norm_num))
  have e1 : (5^5/6^6 * c^6 * (budgetQ f).toReal^6 : ℝ)^(1/5:ℝ) =
      5/6^(6/5:ℝ) * (c * (budgetQ f).toReal)^(6/5:ℝ) := by
    rw [show (5^5/6^6 * c^6 * (budgetQ f).toReal^6 : ℝ) =
        5^5 * (c * (budgetQ f).toReal)^6 / 6^6 by ring,
      fifth_root (by positivity) hq (by positivity), fifth_pow (by norm_num),
      ← Real.rpow_natCast 6 6, ← Real.rpow_mul (by norm_num),
      show ((6:ℕ):ℝ) * -(1/5) = -(6/5) by norm_num, Real.rpow_neg (by norm_num)]
    ring
  rw [e1] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  obtain ⟨hl, h2, -⟩ := needL_spec h hne hδ'
  simp only [Function.comp_apply]
  rw [h2, add_sub_cancel_left, Real.mul_rpow (by positivity) hδ'.le, fifth_pow hl.le, mul_comm]

end OracleCount.PriceLimit
