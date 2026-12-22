module

public import Count.Process
public import Count.Moments

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

/-! The increments use Poisson counts with predictable real weights.
Independence between the next count and the whole past gives the exact
second-moment identity, before bounding the weights by the jump size. -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma centered_map {r : ℝ≥0} {X : Ω → ℕ} (hm : Measurable X)
    (hl : P.map X = poissonMeasure r) :
    Integrable (fun w => (X w:ℝ)-r) P ∧
    Integrable (fun w => ((X w:ℝ)-r)^2) P ∧
    (∫ w, (X w:ℝ)-r ∂P) = 0 ∧
    (∫ w, ((X w:ℝ)-r)^2 ∂P) = r := by
  have hc := poisson_centered r
  have hf := (measurable_of_countable (fun k : ℕ => (k:ℝ)-r)).aestronglyMeasurable
    (μ := P.map X)
  have hg := (measurable_of_countable (fun k : ℕ => ((k:ℝ)-r)^2)).aestronglyMeasurable
    (μ := P.map X)
  rw [← hl, integrable_map_measure hf hm.aemeasurable, integrable_map_measure hg hm.aemeasurable,
    integral_map hm.aemeasurable hf, integral_map hm.aemeasurable hg] at hc
  exact hc

omit [MeasurableSpace Ω] in
private lemma comp_past (r : ℕ → ℝ≥0) (a : Policy) (X : ℕ → Ω → ℕ) (i : ℕ) :
    ∃ f : (Fin i → ℕ) → ℝ, ∀ w, f (past X i w) = compensated r a X i w := by
  let ext (v : Fin i → ℕ) (k : ℕ) (_ : Unit) := if h : k < i then v ⟨k,h⟩ else 0
  refine ⟨fun v => compensated r a (ext v) i (), fun w => ?_⟩
  unfold compensated
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have he : past (ext (past X i w)) j () = past X j w := by
    funext k
    simp [ext, past, lt_trans k.isLt hj']
  rw [he]
  simp [ext, hj', past]

omit [IsProbabilityMeasure P] in
private lemma square_step {U B Z : Ω → ℝ} {b r : ℝ}
    (hu : Integrable U P) (hu₂ : Integrable (fun w => U w ^ 2) P)
    (hb : Measurable B) (hbb : ∀ w, |B w| ≤ b)
    (hz : Integrable Z P) (hz₂ : Integrable (fun w => Z w ^ 2) P)
    (hZ : (∫ w, Z w ∂P) = 0) (hZ₂ : (∫ w, Z w ^ 2 ∂P) = r)
    (hi : IndepFun B Z P)
    (hj : IndepFun (fun w => U w * B w) Z P) :
    Integrable (fun w => U w + B w * Z w) P ∧
    Integrable (fun w => (U w + B w * Z w) ^ 2) P ∧
    (∫ w, U w + B w * Z w ∂P) = (∫ w, U w ∂P) ∧
    (∫ w, (U w + B w * Z w) ^ 2 ∂P) =
      (∫ w, U w ^ 2 ∂P) + ∫ w, r * B w ^ 2 ∂P := by
  have hb' : ∀ᵐ w ∂P, ‖B w‖ ≤ b :=
    Filter.Eventually.of_forall fun w => by rw [norm_eq_abs]; exact hbb w
  have hb₂ : ∀ᵐ w ∂P, ‖B w ^ 2‖ ≤ b^2 :=
    Filter.Eventually.of_forall fun w => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hbb w).trans (le_abs_self b))
  have hm := hu.mul_bdd hb.aestronglyMeasurable hb'
  have hp := hz.bdd_mul hb.aestronglyMeasurable hb'
  have hq := hz₂.bdd_mul (hb.pow_const 2).aestronglyMeasurable hb₂
  have hcross : Integrable (fun w => U w * B w * Z w) P :=
    hj.integrable_mul hm hz
  have hcross' := hcross.const_mul 2
  have hzero := hj.integral_fun_mul_eq_mul_integral hm.aestronglyMeasurable hz.aestronglyMeasurable
  rw [hZ, mul_zero] at hzero
  have hi₂ : IndepFun (fun w => B w ^ 2) (fun w => Z w ^ 2) P :=
    hi.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have he := hi₂.integral_fun_mul_eq_mul_integral
    (hb.pow_const 2).aestronglyMeasurable hz₂.aestronglyMeasurable
  have eq : (fun w => (U w + B w * Z w) ^ 2) = (fun w => U w ^ 2) +
      (fun w => 2 * (U w * B w * Z w)) + (fun w => B w ^ 2 * Z w ^ 2) := by
    funext w
    simp only [Pi.add_apply]
    ring
  refine ⟨hu.add hp, eq.symm ▸ (hu₂.add hcross').add hq, ?_, ?_⟩
  · rw [integral_add hu hp,
      hi.integral_fun_mul_eq_mul_integral hb.aestronglyMeasurable hz.aestronglyMeasurable,
      hZ, mul_zero, add_zero]
  · rw [eq]
    rw [integral_add' (hu₂.add hcross') hq, integral_add' hu₂ hcross',
      integral_const_mul, hzero, mul_zero, add_zero, he, hZ₂, integral_const_mul, mul_comm r]

/-- Finite predictable isometry for centered Poisson counts. -/
theorem compensated_isometry {n : ℕ} {X : ℕ → Ω → ℕ} {a : Policy} {b : ℝ} {r : ℕ → ℝ≥0}
    (hx : ∀ j < n, Measurable (X j)) (hl : ∀ j < n, P.map (X j) = poissonMeasure (r j))
    (hi : iIndepFun (fun j : Fin n => X j.val) P)
    (ha : ∀ i < n, ∀ u, |a i u| ≤ b) :
    Measurable (compensated r a X n) ∧ Integrable (compensated r a X n) P ∧
    Integrable (fun w => compensated r a X n w ^ 2) P ∧ Integrable (varianceSum r a X n) P ∧
    (∫ w, compensated r a X n w ∂P) = 0 ∧
    (∫ w, compensated r a X n w ^ 2 ∂P) = ∫ w, varianceSum r a X n w ∂P := by
  suffices h : ∀ k ≤ n, Measurable (compensated r a X k) ∧ Integrable (compensated r a X k) P ∧
      Integrable (fun w => compensated r a X k w ^ 2) P ∧ Integrable (varianceSum r a X k) P ∧
      (∫ w, compensated r a X k w ∂P) = 0 ∧
      (∫ w, compensated r a X k w ^ 2 ∂P) = ∫ w, varianceSum r a X k w ∂P from h n le_rfl
  intro k hk
  induction k with
  | zero =>
    have e₁ : compensated r a X 0 = fun _ => 0 := by ext; simp [compensated]
    have e₂ : varianceSum r a X 0 = fun _ => 0 := by ext; simp [varianceSum]
    simp [e₁, e₂, measurable_const]
  | succ k ih =>
    obtain ⟨hUm, hu, hu₂, hV, hm, hv⟩ := ih (by omega)
    let U := compensated r a X k
    let B := fun w => a k (past X k w)
    let Z := fun w => (X k w:ℝ) - r k
    obtain ⟨hz, hz₂, hZ, hZ₂⟩ := centered_map (hx k hk) (hl k hk)
    have hp := past_indep (i := k) hk hx hi
    have hB : Measurable B := (measurable_of_countable (a k)).comp
      (measurable_past (X := X) (n := k) (fun j hj => hx _ (by omega)))
    have hbb : ∀ w, |B w| ≤ b := fun w => ha k hk _
    have hc := measurable_of_countable (fun z : ℕ => (z:ℝ) - r k)
    have hZm : Measurable Z := hc.comp (hx k hk)
    have hib : IndepFun B Z P := hp.comp (measurable_of_countable (a k)) hc
    obtain ⟨f, hf⟩ := comp_past r a X k
    have hij : IndepFun (fun w => U w * B w) Z P := by
      unfold U
      simp_rw [← hf]
      exact hp.comp (measurable_of_countable (fun v => f v * a k v)) hc
    obtain ⟨hui, hui₂, hmi, hvi⟩ := square_step hu hu₂ hB hbb hz hz₂ hZ hZ₂ hib hij
    have hb₂ : Integrable (fun w => B w ^ 2) P := by
      apply Integrable.of_bound (hB.pow_const 2).aestronglyMeasurable (b^2)
      refine Filter.Eventually.of_forall fun w => ?_
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hbb w).trans (le_abs_self b))
    have hvar := hb₂.const_mul (r k : ℝ)
    have e₁ : compensated r a X (k+1) = fun w => U w+B w*Z w := by
      funext w
      rw [compensated, Finset.sum_range_succ]
      rfl
    have e₂ : varianceSum r a X (k+1) = fun w => varianceSum r a X k w + r k * B w^2 := by
      funext w
      rw [varianceSum, Finset.sum_range_succ]
      rfl
    rw [e₁, e₂]
    exact ⟨hUm.add (hB.mul hZm), hui, hui₂, hV.add hvar, hmi.trans hm,
      hvi.trans (by rw [hv, integral_add hV hvar])⟩

/-- Unit-bounded predictable mesh policies give a centered statistic with second
moment at most one for every positive mesh size. -/
theorem MeshLaws.mesh_moments {ε : ℝ} {τ : Ω → Finset ℝ}
    (h : MeshLaws P ε τ) {A : ℕ → Policy}
    (ha : ∀ n k, k < n → ∀ v, |A n k v| ≤ 1) {n : ℕ} (hn : 0 < n) :
    let F := compensated (cellRate ε n) (meshPolicy ε A n) (cellData τ n) n
    Measurable F ∧ Integrable F P ∧ Integrable (fun w => F w ^ 2) P ∧
    (∫ w, F w ∂P) = 0 ∧ (∫ w, F w ^ 2 ∂P) ≤ 1 := by
  have hε := h.positive
  have hb : ∀ k < n, ∀ u, |meshPolicy ε A n k u| ≤ ε := by
    intro k hk u
    rw [meshPolicy, abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (ha n k hk u)
  obtain ⟨hm, hi, hi₂, hV, hz, hv⟩ :=
    compensated_isometry (h.measurable n) (h.law n) (h.independent n) hb
  refine ⟨hm, hi, hi₂, hz, hv.trans_le ?_⟩
  have h1 : (∫ _ : Ω, (1 : ℝ) ∂P) = 1 := by simp
  refine (integral_mono hV (integrable_const (1:ℝ)) ?_).trans_eq h1
  intro w
  unfold varianceSum
  calc
    _ ≤ ∑ _ ∈ Finset.range n, 1 / (n : ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      apply le_trans (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr ((hb i (Finset.mem_range.mp hi) _).trans (le_abs_self ε)))
        (NNReal.coe_nonneg (cellRate ε n i)))
      rw [cellRate, Real.coe_toNNReal _ (by positivity)]
      exact le_of_eq (by field_simp)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

end OracleCount
