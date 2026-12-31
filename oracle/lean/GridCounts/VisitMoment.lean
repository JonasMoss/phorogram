module
public import GridCounts.VisitStop
import Mathlib.Tactic

/-! # A fourth moment uniform over all nodes below a block

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The maximum of
the tube bounds at depth j is allowed to grow like (4/3)^j. This
beats the fourth root of the node count and is less than √2^j.
No independence between nodes or scales is required.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_geom (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), (2/(4/3:ℝ)^4)^j ≤ 3 := by
  rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
  have h : 0 ≤ (2/(4/3:ℝ)^4)^(m+1) := by positivity
  linarith

theorem visit_weight_sum (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), (4/3:ℝ)^j/√((2:ℝ)^j) ≤ 20 := by
  have h : 4/3/√2 ≤ (19/20:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (24/17:ℝ) ≤ √2 from le_sqrt_of_sq_le (by norm_num)]
  have he (j : ℕ) : √((2:ℝ)^j) = (√2)^j := by
    rw [← sqrt_sq (show 0 ≤ (√2:ℝ)^j by positivity),pow_right_comm,sq_sqrt (by norm_num)]
  simp_rw [he,← div_pow]
  refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) h j).trans ?_
  rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
  linarith [show (0:ℝ) ≤ (19/20:ℝ)^(m+1) by positivity]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℝ}

theorem visit_fourth {m : ℕ} (s : ℕ → Finset ℕ) (K : ℕ → ℕ → Ω → ℝ) (hM : 0 ≤ M)
    (hs : ∀ j ≤ m, (s j).card ≤ 2^j)
    (hm : ∀ j ≤ m, ∀ i ∈ s j, Measurable (K j i))
    (hi : ∀ j ≤ m, ∀ i ∈ s j, Integrable (fun x => K j i x ^ 4) μ)
    (hb : ∀ j ≤ m, ∀ i ∈ s j, (∫ x, K j i x ^ 4 ∂μ) ≤ M) :
    ∃ U : Ω → ℝ, Measurable U ∧ (∀ x, 0 ≤ U x) ∧
      Integrable (fun x => U x ^ 4) μ ∧ (∫ x, U x ^ 4 ∂μ) ≤ 3*M ∧
      ∀ j ≤ m, ∀ i ∈ s j, ∀ x, K j i x ≤ (4/3:ℝ)^j * U x := by
  let f (j i : ℕ) (x : Ω) := (K j i x / (4/3:ℝ)^j)^4
  let V (x : Ω) := ∑ j ∈ Finset.range (m+1), ∑ i ∈ s j, f j i x
  have hv (x) : 0 ≤ V x := by unfold V f; positivity
  have hfm (j) (hj : j ≤ m) (i) (h : i ∈ s j) : Measurable (f j i) :=
    ((hm j hj i h).div_const _).pow_const _
  have hfi (j) (hj : j ≤ m) (i) (h : i ∈ s j) : Integrable (f j i) μ := by
    simp only [f,div_pow]
    exact (hi j hj i h).div_const _
  have hvm : Measurable V := Finset.measurable_fun_sum _ fun j hj =>
    Finset.measurable_fun_sum _ (hfm j (Finset.mem_range_succ_iff.mp hj))
  have he : (fun x => √(√(V x)) ^ 4) = V := by
    funext x
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (hv x)]
  refine ⟨fun x => √(√(V x)),hvm.sqrt.sqrt,fun _ => sqrt_nonneg _,?_,?_,?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun j hj =>
      integrable_finsetSum _ (hfi j (Finset.mem_range_succ_iff.mp hj))
  · rw [he]
    unfold V
    rw [integral_finsetSum _ (fun j hj =>
      integrable_finsetSum _ (hfi j (Finset.mem_range_succ_iff.mp hj)))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (visit_geom m) hM)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range_succ_iff.mp hj
    rw [integral_finsetSum _ (hfi j hj')]
    calc
      _ ≤ ∑ _ ∈ s j, M/((4/3:ℝ)^j)^4 := by
        refine Finset.sum_le_sum fun i h => ?_
        unfold f
        simp only [div_pow,integral_div]
        gcongr
        exact hb j hj' i h
      _ ≤ (2:ℝ)^j*(M/((4/3:ℝ)^j)^4) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact_mod_cast hs j hj'
      _ = _ := by rw [div_pow 2 _ j,pow_right_comm (4/3:ℝ) 4 j]; ring
  · intro j hj i h x
    have hle : f j i x ≤ V x := by
      refine (Finset.single_le_sum (f := fun i => f j i x) (fun _ _ => by unfold f; positivity) h).trans ?_
      exact Finset.single_le_sum (f := fun j => ∑ i ∈ s j, f j i x)
        (fun _ _ => by unfold f; positivity) (Finset.mem_range_succ_iff.mpr hj)
    rw [← div_le_iff₀' (by positivity)]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (sqrt_nonneg _)
      (hle.trans_eq (congrFun he x).symm)

end OracleCount.GridCone
