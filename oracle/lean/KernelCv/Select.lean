module

public import KernelCv.Basic
public import KernelCv.Expand
public import GeneralPilot.CV

/-! # Selection among linear estimates from the same sample, over a σ-finite measure

`cv_setup` is the oracle inequality for a minimizer of the leave-one-out score over finitely many
kernels. The constant does not depend on the kernels or on their number. -/

open MeasureTheory Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv
open GeneralPilot

variable {μ P : Measure ℝ} {φ : ℝ → ℝ} {n : ℕ}

theorem scoreOn_meas [SFinite μ] {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (scoreOn (n := n) μ K) := by
  unfold scoreOn
  refine Measurable.sub ?_ ((Finset.measurable_sum _ fun p _ => ?_).const_mul _)
  · exact (((linPilot_meas hK).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := μ)).measurable
  · have h1 : Measurable fun X : Fin n → ℝ => (X p.1, X p.2) :=
      (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
    exact hK.comp h1

/-- A measurable choice of the width exists. -/
theorem exists_cvSelect (μ : Measure ℝ) [SFinite μ] {K : ℝ → ℝ → ℝ → ℝ}
    (hK : ∀ b, Measurable (Function.uncurry (K b))) (n : ℕ) :
    ∃ s : (Fin n → ℝ) → Fin (levels n), CvSelect μ K n s := by
  have : Nonempty (Fin (levels n)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  obtain ⟨s, h1, h2⟩ := exists_argmin (ι := Fin (levels n)) (Ω := Fin n → ℝ)
    fun j => scoreOn_meas (μ := μ) (hK (width j))
  exact ⟨s, h1, h2⟩

/-- **Same-sample selection.** The risk of the selected estimate is at most four times the risk of
any candidate, plus a constant times the number of candidates over n. -/
theorem cv_setup [SFinite μ] [IsProbabilityMeasure P] {F : ℝ} (A D₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (K : ι → ℝ → ℝ → ℝ),
      (∀ j, KerSetup μ P φ F A (D₀ * n) (K j)) → ∀ s : (Fin n → ℝ) → ι,
      (∀ j, MeasurableSet {X | s X = j}) →
      (∀ X j, scoreOn μ (K (s X)) X ≤ scoreOn μ (K j) X) →
      Integrable (fun X => genLoss μ φ (K (s X)) X) (Measure.pi fun _ : Fin n => P) ∧
      ∀ k, ∫ X, genLoss μ φ (K (s X)) X ∂(Measure.pi fun _ : Fin n => P) ≤
        4 * genRisk μ P φ (K k) n + C * (Fintype.card ι) / n := by
  set E := KerData.errConst F A D₀ (∫ x, φ x ^ 2 ∂μ)
  refine ⟨2 + 7 * (|E| + 1), by positivity, fun n hn ι _ _ K hK s hs hmin => ?_⟩
  set C := |E| + 1
  have hC : 0 < C := by positivity
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hη : (0:ℝ) < 1 / n := by positivity
  let M (j : ι) : ℝ := genRisk μ P φ (K j) n
  have hM0 (j : ι) : 0 ≤ M j := KerSetup.genRisk_nonneg n
  have hL (j : ι) := ((hK j).loss_risk (by omega : 0 < n)).1
  have hi := integrable_select hL hs
  have hi' : Integrable (fun X => M (s X)) (Measure.pi fun _ : Fin n => P) :=
    integrable_select (L := fun j _ => M j) (fun j => integrable_const _) hs
  refine ⟨hi, fun k => ?_⟩
  have he (j : ι) := (hK j).error_sq_le hn le_rfl
  let U (X : Fin n → ℝ) := errSum (fun j => genScore μ P φ (K j) X)
    (fun j => genLoss μ φ (K j) X) M (1 / n)
  have hU : Integrable U (Measure.pi fun _ : Fin n => P) :=
    integrable_finsetSum _ fun j _ => (he j).1.div_const _
  have hUi : ∫ X, U X ∂(Measure.pi fun _ : Fin n => P) ≤ Fintype.card ι * (C / n) := by
    have : ∫ X, U X ∂(Measure.pi fun _ : Fin n => P) = ∑ j, ∫ X,
        ((genScore μ P φ (K j) X - M j) ^ 2 + (genLoss μ φ (K j) X - M j) ^ 2) / (M j + 1 / n)
          ∂(Measure.pi fun _ : Fin n => P) :=
      integral_finsetSum _ fun j _ => (he j).1.div_const _
    rw [this]
    refine (Finset.sum_le_sum (g := fun _ => C / n) fun j _ => ?_).trans_eq (by simp)
    have hp : 0 < M j + 1 / n := by linarith [hM0 j]
    rw [integral_div, div_le_iff₀ hp]
    refine (he j).2.trans ?_
    rw [mul_div_right_comm]
    have h1 : E / n ≤ C / n := by gcongr; linarith [le_abs_self E]
    exact mul_le_mul h1 (by linarith) (hM0 j) (by positivity)
  have hpt (X : Fin n → ℝ) : genLoss μ φ (K (s X)) X + M (s X) ≤
      4 * M k + 2 * (1 / n) + 7 * U X := by
    refine selection_sum (S := fun j => genScore μ P φ (K j) X)
      (L := fun j => genLoss μ φ (K j) X) (h := s X) (k := k) ?_ hM0 hη
    have h1 := hmin X k
    have h2 (j : ι) : genScore μ P φ (K j) X =
        scoreOn μ (K j) X + ∫ x, φ x ^ 2 ∂μ + 2 * devMean P φ X := by
      simp only [genScore, scoreOn, pairMean, linPilot]; ring
    simp only [h2]; linarith
  have h0 : ∫ X, genLoss μ φ (K (s X)) X ∂(Measure.pi fun _ : Fin n => P) ≤
      ∫ X, (genLoss μ φ (K (s X)) X + M (s X)) ∂(Measure.pi fun _ : Fin n => P) :=
    integral_mono hi (hi.add hi') fun X => le_add_of_nonneg_right (hM0 _)
  refine h0.trans ((integral_mono (hi.add hi')
    ((integrable_const _).add (hU.const_mul 7)) hpt).trans ?_)
  have e1 : ∫ X, (4 * M k + 2 * (1 / n) + 7 * U X) ∂(Measure.pi fun _ : Fin n => P) =
      4 * M k + 2 * (1 / n) + 7 * ∫ X, U X ∂(Measure.pi fun _ : Fin n => P) := by
    rw [integral_add (integrable_const _) (hU.const_mul 7), integral_const_mul]
    simp
  refine e1.trans_le ?_
  have hN : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have h1 : (1:ℝ) / n ≤ Fintype.card ι / n := by gcongr
  calc _ ≤ 4 * M k + 2 * (Fintype.card ι / n) + 7 * (Fintype.card ι * (C / n)) := by linarith
    _ = _ := by ring

end OracleCount.KernelCv
