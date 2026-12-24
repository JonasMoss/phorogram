module
public import AlmostSure.Basic
public import Information.Threshold
import Mathlib.Tactic

/-! A simultaneous bound over finite dictionaries of every size.
Individual exceptional events need not be measurable. -/
open MeasureTheory Filter Real Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information SharpRisk GeneralPilot

theorem dict_union {f : ℝ → ℝ} (hf : H1Density f) {a : ℝ} (_ha : 0 < a)
    (S : ℕ → ℕ → Finset Bins) (hc : ∀ n j, ((S n j).card : ℝ) ≤ Real.exp (a*j))
    (E : ∀ n : ℕ, Bins → Set (Fin n → ℝ))
    (hp : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ∀ B ∈ S n j,
      (sampleLaw f n).real (E n B) ≤ Real.exp (-(a+1)*j-widthScale n)) :
    AlmostSure.Sure f fun n X => ∀ j : ℕ, ∀ B ∈ S n j, X ∉ E n B := by
  have hq : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hsum := hasSum_geometric_of_lt_one (exp_pos _).le hq
  refine ⟨(1-exp (-1))⁻¹ * 720, ?_⟩
  filter_upwards [hp,eventually_gt_atTop 0] with n hn hn'
  have := sampleLaw_prob hf n
  let P := sampleLaw f n
  let U := fun j => ⋃ B ∈ S n j, E n B
  let V := ⋃ j, U j
  have hU (j : ℕ) : P.real (U j) ≤ exp (-1)^j * exp (-widthScale n) := by
    refine (measureReal_biUnion_finset_le (S n j) (E n)).trans ?_
    refine (Finset.sum_le_sum (hn j)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hc n j) (exp_pos _).le).trans_eq ?_
    rw [← exp_natCast_mul,← exp_add,← exp_add]
    congr 1
    ring
  have hV : P.real V ≤ (1-exp (-1))⁻¹ * exp (-widthScale n) := by
    have he := hsum.mul_right (exp (-widthScale n))
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P V)
      (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq.le)) (exp_pos _).le)).mp
    rw [← he.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) he.summable]
    refine (measure_iUnion_le U).trans (tsum_le_tsum fun j => ?_)
    rw [← ofReal_measureReal (measure_ne_top P (U j))]
    exact ENNReal.ofReal_le_ofReal (hU j)
  refine ⟨(toMeasurable P V)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,measureReal_def,measure_toMeasurable]
    refine hV.trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr hq.le))
    have hm : 0 ≤ widthScale n := by unfold widthScale; positivity
    have hb := Real.pow_div_factorial_le_exp _ hm 6
    rw [show widthScale n ^ 6 = (n:ℝ)^2 by rw [← scale_cube,← pow_mul]] at hb
    norm_num [Nat.factorial] at hb
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
    linarith
  · intro X hX j B hB hx
    exact hX (subset_toMeasurable P V (mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨B,hB,hx⟩⟩))

end OracleCount.HaarRisk
