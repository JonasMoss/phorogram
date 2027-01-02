module

public import PseudoRegular.RunGrid
public import PseudoRegular.Regional
import Mathlib.Tactic

/-! One long regular run amortizes any fixed start price. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

private theorem unit_step_mean (a b δ : ℝ) (k : ℕ) :
    (∫ g, modelCost a b δ g k (k+1) ∂gaussLaw) = a^2 * δ^3 / 12 + b := by
  unfold modelCost
  rw [integral_add (integrable_const _)
    (((gaussLaw_sum_sq_integrable _).const_mul b).div_const _),
    integral_div _ fun g : ℕ → ℝ => b * (∑ l ∈ Finset.Ico k (k+1), g l)^2,
    integral_const_mul b, gaussLaw_sum_sq]
  simp

/-- All m unit grid cells can be taken as one run. -/
theorem runRisk_regular (s a b δ : ℝ) {m : ℕ} (hm : 0 < m) :
    runRisk s a b δ m ≤ m * (a^2 * δ^3 / 12 + b) + s := by
  let Y (k : ℕ) (g : ℕ → ℝ) := modelCost a b δ g k (k+1)
  have hi (k : ℕ) (_ : k ∈ Finset.range m) : Integrable (Y k) gaussLaw :=
    modelCost_integrable _ _ _ _ _
  have hsum := integrable_finsetSum _ hi
  have hupper (g : ℕ → ℝ) : opt (costU s a b δ g) m ≤ (∑ k ∈ Finset.range m, Y k g) + s := by
    apply (opt_le_one _ hm).trans
    unfold costU
    refine add_le_add ?_ le_rfl
    simpa [stretch,Y] using
      runEdge_le (modelCost a b δ g) (i := 0) (j := m) (w := 1) zero_lt_one hm (by simp)
  rw [runRisk_def]
  refine (integral_mono (optU_integrable _ _ _ _ _) (hsum.add (integrable_const s)) hupper).trans_eq ?_
  rw [integral_add' hsum (integrable_const _), integral_finsetSum _ hi]
  simp [Y,unit_step_mean,mul_add]

/-- The unpriced regular constant bounds every finite nonnegative run price. -/
theorem priceU_le_regularK {s : ℝ} (hs : 0 ≤ s) : priceU s ≤ regularK := by
  let δ := (6:ℝ)^(1/3:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : δ^3 = 6 := by
    unfold δ
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  by_contra! hh
  have he : 0 < priceU s * δ - 3/2 := by
    change 3/(2*δ) < priceU s at hh
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*δ)).mp hh]
  obtain ⟨m,hm⟩ := exists_nat_gt (s / (priceU s * δ - 3/2))
  have hm' : 0 < m := by exact_mod_cast (div_nonneg hs he.le).trans_lt hm
  have h := (priceU_mul_le hs hδ hm').trans (runRisk_regular s 1 1 δ hm')
  rw [hc] at h
  linarith only [h,(div_lt_iff₀ he).mp hm]

end OracleCount.PseudoRegular
