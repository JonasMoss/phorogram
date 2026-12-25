module

public import TameBins.ProfileLlnMean
import Mathlib.Tactic

/-!
# The law of large numbers: independent stretches

Markov's inequality for the number of events that happen, and Chebyshev's inequality for the
entries of the best lists. The events need not be measurable.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open Greedy (gapLaw points time)

theorem markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (h0 : 0 ≤ᵐ[μ] f) {c θ : ℝ} (hc : ∫ x, f x ∂μ ≤ c) (hθ : 0 < θ) :
    μ {x | θ ≤ f x} ≤ ENNReal.ofReal (c / θ) := by
  have h1 := mul_meas_ge_le_integral_of_nonneg h0 hf θ
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hθ, mul_comm]; exact h1.trans hc

open Classical in
/-- Few of the events `E i` happen, if each of them has a small probability. -/
theorem few_events {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Finset ι) (hA : 0 < A.card) {E : ι → Set Ω} {δ θ : ℝ} (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (h : ∀ i ∈ A, μ (E i) ≤ ENNReal.ofReal δ) :
    μ {x | θ * A.card ≤ ((A.filter fun i => x ∈ E i).card : ℝ)} ≤ ENNReal.ofReal (δ / θ) := by
  let T (i : ι) := toMeasurable μ (E i)
  have hT : ∀ i, MeasurableSet (T i) := fun i => measurableSet_toMeasurable _ _
  have hi : ∀ i ∈ A, Integrable ((T i).indicator fun _ => (1 : ℝ)) μ := fun i _ =>
    (integrable_const _).indicator (hT i)
  have hA' : (0 : ℝ) < A.card := by exact_mod_cast hA
  have h1 : ∫ x, ∑ i ∈ A, (T i).indicator (fun _ => (1 : ℝ)) x ∂μ ≤ A.card * δ := by
    rw [integral_finsetSum _ hi, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    rw [integral_indicator_const _ (hT i), smul_eq_mul, mul_one, measureReal_def,
      measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hδ (h i hi)
  refine (measure_mono fun x hx => ?_).trans ((markov (integrable_finsetSum A hi)
    (.of_forall fun x => Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    h1 (mul_pos hθ hA')).trans_eq ?_)
  · refine le_trans (show θ * A.card ≤ _ from hx) ?_
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hx' : x ∈ E i
    · rw [ite_eq_left hx', indicator_of_mem (subset_toMeasurable _ _ hx')]
    · rw [ite_eq_right hx']; exact indicator_nonneg (fun _ _ => zero_le_one) _
  · congr 1; field_simp

/-- Independent sequences of gaps. -/
def rows (m : ℕ) : Measure (Fin m → ℕ → ℝ) := Measure.pi fun _ => gapLaw

instance (m : ℕ) : IsProbabilityMeasure (rows m) := by unfold rows; infer_instance

variable {m : ℕ}

theorem eval_row (i : Fin m) : MeasurePreserving (Function.eval i) (rows m) gapLaw :=
  measurePreserving_eval _ i

theorem row_le (i : Fin m) (B : Set (ℕ → ℝ)) : rows m {v | v i ∈ B} ≤ gapLaw B := by
  refine (Measure.le_map_apply (eval_row i).aemeasurable B).trans_eq ?_
  rw [(eval_row i).map_eq]

/-- The sum of the squares of the numbers of points. -/
theorem rows_sq (A : Finset (Fin m)) (hA : 0 < A.card) {L : ℕ} (hL : 0 < L) {K : ℝ} (hK : 0 < K) :
    rows m {v | K * (2 * L ^ 2 * A.card) ≤ ∑ i ∈ A, (cnt L (v i) : ℝ) ^ 2} ≤
      ENNReal.ofReal (1 / K) := by
  have h0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hA' : (0 : ℝ) < A.card := by exact_mod_cast hA
  obtain ⟨i1, i2⟩ := cnt_sq (L := L) (by linarith)
  have hi : ∀ i : Fin m, Integrable (fun v : Fin m → ℕ → ℝ => (cnt L (v i) : ℝ) ^ 2) (rows m) :=
    fun i => (eval_row i).integrable_comp_of_integrable i1
  have he : ∀ i : Fin m, ∫ v, (cnt L (v i) : ℝ) ^ 2 ∂rows m = L ^ 2 + L := fun i => by
    rw [← i2, ← (eval_row i).map_eq, integral_map (eval_row i).aemeasurable
      (by rw [(eval_row i).map_eq]; exact i1.aestronglyMeasurable)]
  refine (markov (integrable_finsetSum A fun i _ => hi i)
    (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) (c := 2 * L ^ 2 * A.card) ?_
    (by positivity)).trans_eq (by congr 1; field_simp)
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [he, Finset.sum_const, nsmul_eq_mul]
  have hLL : (L : ℝ) ^ 2 + L ≤ 2 * L ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hLL hA'.le]

/-- **Chebyshev.** The entries of the best lists are close to their means. -/
theorem rows_Z {G s L k : ℕ} (hL : 0 < L) (A : Finset (Fin m)) (hA : 0 < A.card) {lam : Fin m → ℝ}
    (hl : ∀ i, 0 < lam i) {η : ℝ} (hη : 0 < η) :
    rows m {v | η * (L * A.card) ≤ |∑ i ∈ A, (Z G s L k (lam i) (part L (v i)) : ℝ) -
      ∑ i ∈ A, L * rate G s L k (lam i)|} ≤ ENNReal.ofReal (2 / (η ^ 2 * A.card)) := by
  have h0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hA' : (0 : ℝ) < A.card := by exact_mod_cast hA
  obtain ⟨i1, i2⟩ := cnt_sq (L := L) (by linarith)
  let X (i : Fin m) (w : ℕ → ℝ) : ℝ := (Z G s L k (lam i) (part L w) : ℝ)
  have hX : ∀ i, AEMeasurable (X i) gapLaw := fun i =>
    measurable_from_top.comp_aemeasurable (aemeasurable_Z (hl i) k)
  have hX2 : ∀ i, Integrable (fun w => X i w ^ 2) gapLaw ∧
      ∫ w, X i w ^ 2 ∂gapLaw ≤ L ^ 2 + L := fun i => by
    have hle : ∀ᵐ w ∂gapLaw, X i w ^ 2 ≤ (cnt L w : ℝ) ^ 2 := by
      filter_upwards [Z_ae (G := G) (s := s) (L := L) k (lam i)] with w hw
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw) 2
    have h1 : Integrable (fun w => X i w ^ 2) gapLaw := i1.mono'
      ((hX i).pow_const 2).aestronglyMeasurable (by
        filter_upwards [hle] with w hw
        rwa [Real.norm_of_nonneg (sq_nonneg _)])
    exact ⟨h1, (integral_mono_ae h1 i1 hle).trans_eq i2⟩
  have hL2 : ∀ i, MemLp (X i) 2 gapLaw := fun i =>
    (memLp_two_iff_integrable_sq (hX i).aestronglyMeasurable).2 (hX2 i).1
  let X' (i : Fin m) (v : Fin m → ℕ → ℝ) : ℝ := X i (v i)
  have hL2' : ∀ i, MemLp (X' i) 2 (rows m) := fun i => (hL2 i).comp_measurePreserving (eval_row i)
  have hv : ∀ i, Var[X' i; rows m] ≤ L ^ 2 + L := fun i => by
    refine (variance_le_expectation_sq (hL2' i).aestronglyMeasurable).trans ?_
    refine le_trans (le_of_eq ?_) (hX2 i).2
    rw [← (eval_row i).map_eq, integral_map (eval_row i).aemeasurable
      (by rw [(eval_row i).map_eq]; exact (hX2 i).1.aestronglyMeasurable)]
    rfl
  have hind : iIndepFun X' (rows m) := iIndepFun_pi hX
  have hm : ∀ i, ∫ v, X' i v ∂rows m = L * rate G s L k (lam i) := fun i => by
    have : ∫ v, X' i v ∂rows m = ∫ w, X i w ∂gapLaw := by
      rw [← (eval_row i).map_eq, integral_map (eval_row i).aemeasurable
        (by rw [(eval_row i).map_eq]; exact (hX i).aestronglyMeasurable)]
    rw [this, rate]; field_simp; rfl
  have hv' : Var[∑ i ∈ A, X' i; rows m] ≤ 2 * L ^ 2 * A.card := by
    rw [IndepFun.variance_sum (fun i _ => hL2' i) fun i _ j _ hij => hind.indepFun hij]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hv i).trans ?_
    rw [nsmul_eq_mul]
    have hLL : (L : ℝ) ^ 2 + L ≤ 2 * L ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hLL hA'.le]
  have hc := meas_ge_le_variance_div_sq (memLp_finsetSum' A fun i _ => hL2' i)
    (show 0 < η * (L * A.card) by positivity)
  have hm' : ∫ v, (∑ i ∈ A, X' i) v ∂rows m = ∑ i ∈ A, L * rate G s L k (lam i) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hL2' i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ => hm i
  rw [hm'] at hc
  simp only [Finset.sum_apply] at hc
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc Var[∑ i ∈ A, X' i; rows m] * (η ^ 2 * A.card)
      ≤ 2 * L ^ 2 * A.card * (η ^ 2 * A.card) := by gcongr
    _ = _ := by ring

end TameBins.Profile.Lln
