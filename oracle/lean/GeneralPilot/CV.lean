module

public import GeneralPilot.Loss
public import GeneralPilot.Selection

/-! # Selection among linear estimates from the same sample

`cv_risk` is the oracle inequality for a minimizer of the leave-one-out score over a finite
list of good kernels. The constant does not depend on the kernels or on their number.
`exists_cv_index` gives a measurable minimizer. -/

open MeasureTheory Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ}

theorem linPilot_meas {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable fun z : (Fin n → ℝ) × ℝ => linPilot K z.1 z.2 := by
  unfold linPilot
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact hK.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

theorem cvScore_meas {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (cvScore (n := n) K) := by
  have := unitVol_isProb
  unfold cvScore
  simp only [unit_int]
  refine Measurable.sub ?_ ((Finset.measurable_sum _ fun p _ => ?_).const_mul _)
  · exact (((linPilot_meas hK).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := unitVol)).measurable
  · have h1 : Measurable fun X : Fin n → ℝ => (X p.1, X p.2) :=
      (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
    exact hK.comp h1

/-- A measurable minimizer of the score over a finite nonempty list of kernels. -/
theorem exists_cv_index {ι : Type*} [Finite ι] [Nonempty ι] {K : ι → ℝ → ℝ → ℝ}
    (hK : ∀ j, Measurable (Function.uncurry (K j))) (n : ℕ) :
    ∃ s : (Fin n → ℝ) → ι, (∀ j, MeasurableSet {X | s X = j}) ∧
      ∀ X j, cvScore (K (s X)) X ≤ cvScore (K j) X :=
  exists_argmin fun j => cvScore_meas (hK j)

/-- A selection with measurable level sets from integrable nonnegative losses is integrable. -/
theorem integrable_select {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {ν : Measure Ω}
    {L : ι → Ω → ℝ} (hL : ∀ j, Integrable (L j) ν) {s : Ω → ι}
    (hs : ∀ j, MeasurableSet {ω | s ω = j}) : Integrable (fun ω => L (s ω) ω) ν := by
  classical
  have h1 : (fun ω => L (s ω) ω) = fun ω => ∑ j, {ω | s ω = j}.indicator (L j) ω := by
    funext ω
    rw [Finset.sum_eq_single (s ω)]
    · simp
    · intro j _ hj
      exact indicator_of_notMem (fun h : s ω = j => hj h.symm) _
    · simp
  rw [h1]
  exact integrable_finsetSum _ fun j _ => (hL j).indicator (hs j)

/-- **Same-sample selection, with the risk of the selected index.** The left side contains the
risk table evaluated at the selected index in addition to the realized loss. -/
theorem cv_risk_table (h : H1Density f) (A D₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (K : ι → ℝ → ℝ → ℝ),
      (∀ j, GoodKernel A (D₀ * n) (K j)) → ∀ s : (Fin n → ℝ) → ι,
      (∀ j, MeasurableSet {X | s X = j}) →
      (∀ X j, cvScore (K (s X)) X ≤ cvScore (K j) X) →
      ∀ M : ι → ℝ, (∀ j, M j = ∫ X, sqDist (linPilot (K j) X) f ∂sampleLaw f n) →
      Integrable (fun X => sqDist (linPilot (K (s X)) X) f) (sampleLaw f n) ∧
      Integrable (fun X => M (s X)) (sampleLaw f n) ∧
      ∀ k, ∫ X, sqDist (linPilot (K (s X)) X) f ∂sampleLaw f n + ∫ X, M (s X) ∂sampleLaw f n ≤
        4 * M k + C * (Fintype.card ι) / n := by
  have := h.prob
  obtain ⟨C, hC, hE⟩ := linPilot_error h A D₀
  refine ⟨2 + 7 * C, by positivity, fun n hn ι _ _ K hK s hs hmin M hM => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hη : (0:ℝ) < 1 / n := by positivity
  have hM0 (j : ι) : 0 ≤ M j := by
    rw [hM j]; exact integral_nonneg fun _ => sqDist_nonneg _ _
  have hL (j : ι) := (linPilot_risk h (hK j) (by omega : 0 < n)).1
  have hi := integrable_select hL hs
  have hi' : Integrable (fun X => M (s X)) (sampleLaw f n) :=
    integrable_select (L := fun j _ => M j) (fun j => integrable_const _) hs
  refine ⟨hi, hi', fun k => ?_⟩
  have he (j : ι) := hE n hn _ (K j) le_rfl (hK j) (M j) (hM j)
  let U (X : Fin n → ℝ) := errSum (fun j => shiftScore f (K j) X)
    (fun j => sqDist (linPilot (K j) X) f) M (1 / n)
  have hU : Integrable U (sampleLaw f n) :=
    integrable_finsetSum _ fun j _ => (he j).1.div_const _
  have hUi : ∫ X, U X ∂sampleLaw f n ≤ Fintype.card ι * (C / n) := by
    have : ∫ X, U X ∂sampleLaw f n = ∑ j, ∫ X, ((shiftScore f (K j) X - M j) ^ 2 +
        (sqDist (linPilot (K j) X) f - M j) ^ 2) / (M j + 1 / n) ∂sampleLaw f n :=
      integral_finsetSum _ fun j _ => (he j).1.div_const _
    rw [this]
    refine (Finset.sum_le_sum (g := fun _ => C / n) fun j _ => ?_).trans_eq (by simp)
    have hp : 0 < M j + 1 / n := by linarith [hM0 j]
    rw [integral_div, div_le_iff₀ hp]
    refine (he j).2.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpt (X : Fin n → ℝ) : sqDist (linPilot (K (s X)) X) f + M (s X) ≤
      4 * M k + 2 * (1 / n) + 7 * U X :=
    selection_sum (S := fun j => shiftScore f (K j) X)
      (L := fun j => sqDist (linPilot (K j) X) f) (h := s X) (k := k)
      (by simp only [shiftScore]; linarith [hmin X k]) hM0 hη
  rw [← integral_add hi hi']
  refine (integral_mono (hi.add hi') ((integrable_const _).add (hU.const_mul 7)) hpt).trans ?_
  have e1 : ∫ X, (4 * M k + 2 * (1 / n) + 7 * U X) ∂sampleLaw f n =
      4 * M k + 2 * (1 / n) + 7 * ∫ X, U X ∂sampleLaw f n := by
    rw [integral_add (integrable_const _) (hU.const_mul 7), integral_const_mul]
    simp
  refine e1.trans_le ?_
  have hN : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have h1 : (1:ℝ) / n ≤ Fintype.card ι / n := by gcongr
  calc _ ≤ 4 * M k + 2 * (Fintype.card ι / n) + 7 * (Fintype.card ι * (C / n)) := by linarith
    _ = _ := by ring

/-- **Same-sample selection.** The risk of the selected estimate is at most four times the
risk of any candidate, plus a constant times the number of candidates over n. -/
theorem cv_risk {f : ℝ → ℝ} (h : H1Density f) (A D₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (K : ι → ℝ → ℝ → ℝ),
      (∀ j, GoodKernel A (D₀ * n) (K j)) → ∀ s : (Fin n → ℝ) → ι,
      (∀ j, MeasurableSet {X | s X = j}) →
      (∀ X j, cvScore (K (s X)) X ≤ cvScore (K j) X) →
      Integrable (fun X => sqDist (linPilot (K (s X)) X) f) (sampleLaw f n) ∧
      ∀ k, ∫ X, sqDist (linPilot (K (s X)) X) f ∂sampleLaw f n ≤
        4 * (∫ X, sqDist (linPilot (K k) X) f ∂sampleLaw f n) +
          C * (Fintype.card ι) / n := by
  obtain ⟨C, hC, hE⟩ := cv_risk_table h A D₀
  refine ⟨C, hC, fun n hn ι _ _ K hK s hs hmin => ?_⟩
  obtain ⟨h1, _, h3⟩ := hE n hn K hK s hs hmin _ fun _ => rfl
  refine ⟨h1, fun k => le_trans ?_ (h3 k)⟩
  exact le_add_of_nonneg_right (integral_nonneg fun X =>
    integral_nonneg fun _ => sqDist_nonneg _ _)

end OracleCount.GeneralPilot
