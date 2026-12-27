module
public import Penalised.FastRefreshGrid
public import Penalised.FastPrunedScore
import Mathlib.Tactic

/-! Bounds from cellwise second moments, including pilot selection correlated with the retained counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshRetention
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian RefreshFrame RefreshPilot RefreshSum RefreshPlan RefreshTies PressureGrid
open scoped Classical

variable {m : ℕ} {κ : Type} (P : Plan m κ) (k : κ)

def number (x : Draw m) := ((assigned P k x).card : ℝ)
def expected := ∫ x, number P k x ∂joint (Axis m)

theorem lp_number : MemLp (number P k) 2 (joint (Axis m)) := by
  have hm : Measurable (number P k) := by
    have he : number P k = fun x =>
        ∑ i, {y | P.tag y i = k}.indicator (1 : Draw m → ℝ) x := by
      ext x
      simp [number,assigned,Set.indicator]
    rw [he]
    exact Finset.measurable_fun_sum _ fun i _ => measurable_one.indicator (P.meas k i)
  refine MemLp.of_bound hm.aestronglyMeasurable (m:ℝ) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,number,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_univ.trans
    (Fintype.card_fin m)))

theorem expected_nonneg : 0 ≤ expected P k :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

theorem uniform {B : ℝ} (h : ∀ x, number P k x ≤ B) : expected P k ≤ B := by
  have hi := (lp_number P k).integrable (by norm_num)
  simpa [expected] using integral_mono hi (integrable_const B) h

/-- There is no independence assumption on the random set S. -/
theorem cells {δ : Type} [Fintype δ] (S : Draw m → Finset δ) (M : δ → Draw m → ℝ)
    {B V : ℝ} (hb : 0 ≤ B) (hs : ∀ x, ((S x).card:ℝ) ≤ B)
    (hN : ∀ x, number P k x ≤ ∑ i ∈ S x, M i x)
    (hi : ∀ i, Integrable (fun x => M i x ^ 2) (joint (Axis m)))
    (hv : ∀ i, (∫ x, M i x ^ 2 ∂joint (Axis m)) ≤ V) :
    expected P k ^ 2 ≤ B * (Fintype.card δ * V) := by
  have h := variance_nonneg (number P k) (joint (Axis m))
  rw [variance_eq_sub (lp_number P k)] at h
  have h₁ : expected P k ^ 2 ≤ ∫ x, number P k x ^ 2 ∂joint (Axis m) := sub_nonneg.mp h
  have hj : Integrable (fun x => ∑ i, M i x ^ 2) (joint (Axis m)) :=
    integrable_finsetSum _ fun i _ => hi i
  refine h₁.trans ((integral_mono (lp_number P k).integrable_sq (hj.const_mul B)
    (fun x => (pow_le_pow_left₀ (show 0 ≤ number P k x from Nat.cast_nonneg _) (hN x) 2).trans
      (selected_retained_bound (S x) (fun i => M i x) (hs x)))).trans ?_)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  apply mul_le_mul_of_nonneg_left _ hb
  simpa using (Finset.sum_le_card_nsmul Finset.univ _ V fun i _ => hv i)

end OracleCount.Penalised.Extreme.Fast.RefreshRetention
