module

public import TameBins.RestInside
public import TameBins.NormalMain

/-!
# Adding up the pieces

`close_of_arm`: for samples of fixed size, the number of bins in an arm with a small variance is
close to a constant. `var_of_close`: if the number of bins in each of finitely many pieces is close
to a statistic `T i`, and the pieces miss a bounded number of bins, then the number of all bins minus
the sum of the `T i` has a small variance. The pieces need not be independent.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Rest
open OracleCount (Batch draw poissonSample measurable_draw)
open OracleCount.CLT
open _root_.TameBins.Normal

variable {f : ℝ → ℝ} {D I : Set ℝ} {count : ∀ n : ℕ, (Fin n → ℝ) → ℕ} {δ : ℝ} {n : ℕ}

/-- **An arm for samples of fixed size.** The constant is absolute. -/
theorem close_of_arm : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ)
    (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (I : Set ℝ) (δ : ℝ), Density f →
      SmallArm f D count I δ → ∀ᶠ n : ℕ in atTop, ∃ m : ℝ, Close f D count I (C * δ) n fun _ => m := by
  obtain ⟨C, hC, h⟩ := transfer_window (δ := 1/2) (by norm_num)
  refine ⟨2 * C + 2, by positivity, fun f D count I δ hf ⟨O, hO, hO2, h1⟩ => ?_⟩
  have := hf.prob
  filter_upwards [h, h1] with n h ⟨Y, hY, hY2, hYv, E, hE, hE2, hW⟩
  have hmY := hY.mono (countField_le O) le_rfl
  set m := ∫ w, Y w ∂poissonSample (law f) n
  have hc : Measurable[countField O] fun _ : Batch => m := @measurable_const _ _ _ (countField O) _
  have iY : Integrable (fun w => (Y w - m) ^ 2) (poissonSample (law f) n) :=
    (hY2.sub (memLp_const m)).integrable_sq
  have k1 := h (law f) O hO (by linarith) (fun w => (Y w - m) ^ 2) ((hY.sub hc).pow_const 2)
    (fun w => sq_nonneg _) iY
  have j1 : Integrable (fun X : Fin n → ℝ => (Y (draw n X) - m) ^ 2) (samples f n) :=
    OracleCount.integrable_iid iY
  rw [variance_eq_integral hmY.aemeasurable] at hYv
  have l1 : ∫ X, (Y (draw n X) - m) ^ 2 ∂samples f n ≤ C * (δ * n) :=
    k1.trans (mul_le_mul_of_nonneg_left hYv hC)
  refine ⟨m, fun X => |Y (draw n X) - m| + |E X|, ?_, ?_, ?_⟩
  · exact MemLp.add ((memLp_two_iff_integrable_sq
      ((hmY.comp (measurable_draw n)).sub_const m).aestronglyMeasurable).2 j1).abs hE.abs
  · calc _ ≤ ∫ X, (2 * (Y (draw n X) - m) ^ 2 + 2 * E X ^ 2) ∂samples f n := by
          refine integral_mono_of_nonneg (.of_forall fun X => sq_nonneg _)
            ((j1.const_mul 2).add (hE.integrable_sq.const_mul 2)) (.of_forall fun X => ?_)
          have := sq_nonneg (|Y (draw n X) - m| - |E X|)
          have a1 := sq_abs (Y (draw n X) - m)
          have a2 := sq_abs (E X)
          simp only
          nlinarith
      _ = 2 * ∫ X, (Y (draw n X) - m) ^ 2 ∂samples f n + 2 * ∫ X, E X ^ 2 ∂samples f n := by
          rw [integral_add (j1.const_mul 2) (hE.integrable_sq.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by nlinarith
  · filter_upwards [hW] with X hX s hs hc
    have := hX s hs hc
    have h3 := abs_add_le ((inside I s : ℝ) - Y (draw n X)) (Y (draw n X) - m)
    rw [sub_add_sub_cancel] at h3
    linarith [le_abs_self (E X)]

/-- **The variance of the rest.** `R` is the number of all bins minus the statistics of the pieces. -/
theorem var_of_close (hf : Density f) {ι : Type*} [Fintype ι] {I : ι → Set ℝ}
    {T : ι → (Fin n → ℝ) → ℝ} {R : (Fin n → ℝ) → ℝ} (hR : AEStronglyMeasurable R (samples f n))
    (hT : ∀ i, Close f D count (I i) δ n (T i)) {B b : ℝ}
    (h : ∀ᵐ X ∂samples f n, ∃ s, Gap.IsBest f D X s ∧ (Gap.cells n s).length = count n X ∧
      |R X + b - ∑ i, ((inside (I i) s : ℝ) - T i X)| ≤ B) :
    Var[R; samples f n] ≤ (Fintype.card ι + 1) * (B ^ 2 + Fintype.card ι * (δ * n)) := by
  have := hf.prob
  have : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  choose E hE hE2 hW using hT
  have hi : ∀ i ∈ Finset.univ, Integrable (fun X => E i X ^ 2) (samples f n) := fun i _ =>
    (hE i).integrable_sq
  calc Var[R; samples f n] = Var[fun X => R X + b; samples f n] := (variance_add_const hR b).symm
    _ ≤ ∫ X, (R X + b) ^ 2 ∂samples f n := variance_le_expectation_sq (hR.add_const b)
    _ ≤ ∫ X, (Fintype.card ι + 1) * (B ^ 2 + ∑ i, E i X ^ 2) ∂samples f n := by
        refine integral_mono_of_nonneg (.of_forall fun X => sq_nonneg _)
          (((integrable_const _).add (integrable_finsetSum _ hi)).const_mul _) ?_
        filter_upwards [h, ae_all_iff.2 hW] with X ⟨s, hs, hc, hX⟩ hW
        have h1 : |R X + b| ≤ B + ∑ i, |E i X| := by
          have h2 : |∑ i, ((inside (I i) s : ℝ) - T i X)| ≤ ∑ i, |E i X| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
              (hW i s hs hc).trans (le_abs_self _))
          have h3 := abs_add_le (R X + b - ∑ i, ((inside (I i) s : ℝ) - T i X))
            (∑ i, ((inside (I i) s : ℝ) - T i X))
          rw [sub_add_cancel] at h3
          linarith
        have h5 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option ι)))
          (f := fun o => o.elim B fun i => |E i X|)
        simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.card_univ,
          Fintype.card_option, sq_abs, Nat.cast_add, Nat.cast_one] at h5
        refine le_trans ?_ h5
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := by
        rw [integral_const_mul, integral_add (integrable_const _) (integrable_finsetSum _ hi),
          integral_finsetSum _ hi, integral_const]
        simp only [probReal_univ, one_smul]
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
        calc _ ≤ ∑ _i : ι, δ * n := Finset.sum_le_sum fun i _ => hE2 i
          _ = _ := by simp

end TameBins.Rest
