module
public import Penalised.FastBridgeScore
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Finite bridge refresh. The array may be indexed by individual Gaussian
innovations or whole cells. The pilot and all revealed exterior data are
collected in the first factor. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse.Bridge
open MeasureTheory
variable {ι X Ω : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
  {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Use the fresh array on the set marked true. -/
def refresh (s : ι → Bool) (x y : ι → X) (i : ι) := if s i then y i else x i

/-- Save the discarded coordinates in the second array. -/
def exchange (s : ι → Bool) (z : (ι → X) × (ι → X)) :=
  (refresh s z.1 z.2, refresh s z.2 z.1)

theorem exchange_law (s : ι → Bool) :
    MeasurePreserving (exchange s) ((Measure.pi μ).prod (Measure.pi μ))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  let f (i : ι) : X × X → X × X := if s i then Prod.swap else id
  have hf (i : ι) : MeasurePreserving (f i) ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
    unfold f
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have h := measurePreserving_arrowProdEquivProdArrow X X ι μ μ
  have g := measurePreserving_pi _ _ hf
  convert h.comp (g.comp h.symm) using 1
  ext z i
  · change _ = (f i (z.1 i, z.2 i)).1
    simp [f, exchange, refresh]; split <;> rfl
  · change _ = (f i (z.1 i, z.2 i)).2
    simp [f, exchange, refresh]; split <;> rfl


abbrev arrayLaw := (Measure.pi μ).prod (Measure.pi μ)

theorem refresh_law (s : ι → Bool) :
    MeasurePreserving (fun z => refresh s z.1 z.2) (arrayLaw μ) (Measure.pi μ) :=
  measurePreserving_fst.comp (exchange_law μ s)

/-- Pilot-measurable selection retains the joint law of the pilot, refreshed
coordinates, and the complementary copy. The pilot can include all data
outside the refreshed block, with arbitrary dependence within that factor. -/
theorem pilot_exchange {s : Ω → ι → Bool} (hs : Measurable s) :
    MeasurePreserving (fun z => (z.1, exchange (s z.1) z.2))
      (ν.prod (arrayLaw μ)) (ν.prod (arrayLaw μ)) := by
  apply (MeasurePreserving.id ν).skew_product (g := fun w => exchange (s w))
  · unfold Function.uncurry exchange refresh
    apply Measurable.prodMk
    all_goals
      refine measurable_pi_iff.mpr fun i => ?_
      apply Measurable.ite
      · exact (measurableSet_singleton true).preimage
          ((measurable_pi_apply i).comp (hs.comp measurable_fst))
      · fun_prop
      · fun_prop
  · exact .of_forall fun w => (exchange_law μ (s w)).map_eq

theorem pilot_refresh {s : Ω → ι → Bool} (hs : Measurable s) :
    MeasurePreserving (fun z => (z.1, refresh (s z.1) z.2.1 z.2.2))
      (ν.prod (arrayLaw μ)) (ν.prod (Measure.pi μ)) :=
  ((MeasurePreserving.id ν).prod measurePreserving_fst).comp (pilot_exchange μ hs)

/-- Replacing one innovation shows that a test not reading it has zero
correlation with its centred score. -/
theorem centred_coordinate (i : ι) (f : (ι → X) → ℝ) (g : X → ℝ)
    (ind : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y)
    (hg : AEStronglyMeasurable g (μ i)) (hz : ∫ x, g x ∂μ i = 0)
    (hf : AEStronglyMeasurable (fun x => f x * g (x i)) (Measure.pi μ)) :
    (∫ x, f x * g (x i) ∂Measure.pi μ) = 0 := by
  classical
  let s (j : ι) := decide (j = i)
  have h := refresh_law μ s
  have he := measurePreserving_eval μ i
  have h₁ : (∫ x, g (x i) ∂Measure.pi μ) = 0 := by
    have := integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hg :
      AEStronglyMeasurable g ((Measure.pi μ).map (Function.eval i)))
    rw [he.map_eq, hz] at this
    exact this.symm
  have h₂ := integral_map h.measurable.aemeasurable (f := fun x => f x * g (x i))
    (by rw [h.map_eq]; exact hf)
  rw [h.map_eq] at h₂
  rw [h₂]
  have heq (z : (ι → X) × (ι → X)) :
      f (refresh s z.1 z.2) = f z.1 :=
    ind _ _ fun j hji => by simp [refresh, s, hji]
  trans ∫ z, f z.1 * g (z.2 i) ∂arrayLaw μ
  · refine integral_congr_ae (.of_forall fun z => ?_)
    change f (refresh s z.1 z.2) * g (refresh s z.1 z.2 i) = _
    rw [heq]
    simp [s, refresh]
  · rw [integral_prod_mul f (fun y : ι → X => g (y i)), h₁, mul_zero]

/-- The multiplier may read the pilot, the exterior and every other
original innovation. Only refreshed coordinates may contribute. -/
theorem refresh_cancellation
    (s : Ω → ι → Bool) (C : Ω → (ι → X) → ℝ)
    (keep : ι → Ω → (ι → X) → ℝ) (g : ι → X → ℝ)
    (active : ∀ i w x, s w i = false → keep i w x = 0)
    (predict : ∀ i w x y, (∀ j, j ≠ i → x j = y j) → keep i w x = keep i w y)
    (hg : ∀ i, AEStronglyMeasurable (g i) (μ i)) (hz : ∀ i, ∫ x, g i x ∂μ i = 0)
    (hi : ∀ i, Integrable (fun z => C z.1 (refresh (s z.1) z.2.1 z.2.2) *
      (keep i z.1 z.2.1 * g i (z.2.1 i))) (ν.prod (arrayLaw μ))) :
    (∫ z, C z.1 (refresh (s z.1) z.2.1 z.2.2) *
      (∑ i, keep i z.1 z.2.1 * g i (z.2.1 i)) ∂ν.prod (arrayLaw μ)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_prod _ (hi i)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(hi i).prod_right_ae] with w hw
  rw [integral_prod_symm _ hw]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hw.prod_left_ae] with y hy
  change ∫ x, C w (refresh (s w) x y) * (keep i w x * g i (x i)) ∂Measure.pi μ = 0
  simp_rw [← mul_assoc]
  refine centred_coordinate μ i (fun x => C w (refresh (s w) x y) * keep i w x) (g i)
    ?_ (hg i) (hz i) ?_
  · intro x x' h
    rw [predict i w x x' h]
    cases hs : s w i with
    | false => simp [active i w x' hs]
    | true =>
      have eq : refresh (s w) x y = refresh (s w) x' y := by
        funext j
        by_cases hj : j = i
        · simp [refresh, hj, hs]
        · simp [refresh, h j hj]
      rw [eq]
  · simpa only [mul_assoc] using hy.aestronglyMeasurable

open ProbabilityTheory

theorem gaussian_score_mean :
    (∫ x, x ^ 2 - 1 ∂gaussianReal 0 1) = 0 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal, sub_zero] at h
  have m : MemLp (fun x => x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  rw [integral_sub m.integrable_sq (integrable_const _), h]
  simp

abbrev gaussianLaw (ν : Measure Ω) (ι : Type*) [Fintype ι] :=
  ν.prod (arrayLaw (fun _ : ι => gaussianReal 0 1))

/-- The two applications in the response-tube argument take the mask to be
either identically true or the complement of the pilot selection. -/
theorem gaussian_refresh_bound
    (s : Ω → ι → Bool) (C : Ω → (ι → ℝ) → ℝ)
    (keep : ι → Ω → (ι → ℝ) → ℝ)
    (active : ∀ i w x, s w i = false → keep i w x = 0)
    (predict : ∀ i w x y, (∀ j, j ≠ i → x j = y j) → keep i w x = keep i w y)
    (hc : MemLp (fun z => C z.1 z.2.1) 2 (gaussianLaw ν ι))
    (hs : Measurable s)
    (hi : ∀ i, MemLp (fun z => keep i z.1 z.2.1 * ((z.2.1 i)^2 - 1)) 2
      (gaussianLaw ν ι)) :
    |∫ z, C z.1 z.2.1 * (∑ i, keep i z.1 z.2.1 * ((z.2.1 i)^2 - 1)) ∂gaussianLaw ν ι| ≤
    Real.sqrt (∫ z, (C z.1 z.2.1 - C z.1 (refresh (s z.1) z.2.1 z.2.2))^2 ∂gaussianLaw ν ι) *
    Real.sqrt (∫ z, (∑ i, keep i z.1 z.2.1 * ((z.2.1 i)^2 - 1))^2 ∂gaussianLaw ν ι) := by
  have hr : MemLp (fun z => C z.1 (refresh (s z.1) z.2.1 z.2.2)) 2 (gaussianLaw ν ι) :=
    hc.comp_measurePreserving (pilot_exchange _ hs)
  refine refresh_bound hc hr (memLp_finsetSum _ fun i _ => hi i) ?_
  exact refresh_cancellation (fun _ => gaussianReal 0 1) s C keep (fun _ x => x^2 - 1)
    active predict (fun _ => by fun_prop) (fun _ => gaussian_score_mean)
    (fun i => hr.integrable_mul (hi i))

end OracleCount.Penalised.Extreme.Fast.LongResponse.Bridge
