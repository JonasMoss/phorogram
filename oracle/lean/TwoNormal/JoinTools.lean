module

public import TwoNormal.JoinFirst
public import TameBins.GapLastInterface
import Mathlib.Tactic

/-!
# Tools for the assembly

* `num_far`: the number of observations in an interval is within `A √n` of its mean, by Chebyshev.
* `split_event`: a bad event for each number of observations in the interval gives one bad event.
* `Usually.and`, `Usually.mono`, `usually_of_each`: statements that hold up to a small probability.
* `inside_two`, `inside_three`: the bins of an interval in three parts.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open TameBins.FlatPiece (smp num Restricts)
open FreeCuts (Knot)
open OracleCount (iidLaw inside mem_inside)

variable {f h : ℝ → ℝ} {n K : ℕ} {J : Fin K → Set ℝ}

/-! ## The number of observations in an interval -/

/-- A sum of indicators: the number of observations in the interval. -/
theorem num_sum (a b : ℝ) : (fun X : Fin n → ℝ => (num a b X : ℝ)) =
    ∑ i, fun X : Fin n → ℝ => (Ico a b).indicator (fun _ => (1 : ℝ)) (X i) := by
  classical
  funext X
  simp only [num, inside, Finset.sum_apply, indicator]
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by congr

/-- **Chebyshev** for the number of observations in an interval. -/
theorem num_far (hf : Density f) (a b : ℝ) (hn : 0 < n) {A : ℝ} (hA : 0 < A) :
    (samples f n).real {X | A * √n ≤ |(num a b X : ℝ) - n * (law f).real (Ico a b)|} ≤
      1 / A ^ 2 := by
  have := hf.prob
  have := hf.prob_samples n
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  let g : ℝ → ℝ := (Ico a b).indicator fun _ => 1
  have hg : Measurable g := measurable_const.indicator measurableSet_Ico
  have hb (x : ℝ) : g x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ Ico a b <;> simp [g, hx]
  have hm : MemLp g 2 (law f) := MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  have hN : MemLp (fun X : Fin n → ℝ => (num a b X : ℝ)) 2 (samples f n) := by
    refine MemLp.of_bound ((measurable_of_countable _).comp
      (FlatPiece.measurable_num a b)).aestronglyMeasurable n (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact_mod_cast FlatPiece.num_le a b X
  have hv : Var[fun X : Fin n → ℝ => (num a b X : ℝ); samples f n] ≤ n := by
    rw [num_sum, samples, variance_sum_pi (X := fun _ => g) fun _ => hm]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    exact (variance_le_sq_of_bounded (ae_of_all _ hb) hg.aemeasurable).trans (by norm_num)
  have he : ∫ X, (num a b X : ℝ) ∂samples f n = n * (law f).real (Ico a b) := by
    have e1 (i : Fin n) : ∫ X : Fin n → ℝ, g (X i) ∂samples f n = (law f).real (Ico a b) := by
      have h1 := (measurePreserving_eval (fun _ : Fin n => law f) i).map_eq
      rw [samples, ← integral_map (φ := fun X : Fin n → ℝ => X i) (f := g)
        (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]
      refine (congrArg (fun μ => ∫ x, g x ∂μ) h1).trans ?_
      simp only [g]
      rw [integral_indicator measurableSet_Ico]; simp
    have e2 (i : Fin n) : Integrable (fun X : Fin n → ℝ => g (X i)) (samples f n) :=
      (hm.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n => law f) i)).integrable one_le_two
    rw [num_sum, show (∑ i, fun X : Fin n → ℝ => (Ico a b).indicator (fun _ => (1 : ℝ)) (X i)) =
      fun X => ∑ i, g (X i) from funext fun X => Finset.sum_apply _ _ _,
      integral_finsetSum _ fun i _ => e2 i]
    simp [e1]
  have h1 := meas_ge_le_variance_div_sq hN (c := A * √n) (by positivity)
  rw [he] at h1
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)), mul_pow,
    Real.sq_sqrt h0.le, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg A]

/-- One bad event for the sample from a bad event for each number of observations. -/
theorem split_event {μ κ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] {a b : ℝ}
    (hR : Restricts n μ κ (Ico a b) a (b - a)) {T : ∀ k, Set (Fin k → ℝ)} {η : ℝ}
    (hT : ∀ k, (iidLaw κ k).real (T k) ≤ η) : ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
      (iidLaw μ n).real S ≤ η ∧ ∀ X ∉ S, smp a b X ∉ T _ := by
  classical
  let T' k := toMeasurable (iidLaw κ k) (T k)
  have hm k : MeasurableSet (T' k) := measurableSet_toMeasurable _ _
  let V k : (Fin k → ℝ) → ℝ := (T' k).indicator fun _ => 1
  have hV k : Integrable (V k) (iidLaw κ k) := (integrable_const 1).indicator (hm k)
  have hb k : ∫ y, V k y ∂iidLaw κ k ≤ η := by
    simp only [V]
    rw [integral_indicator (hm k)]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    rw [measureReal_def, measure_toMeasurable]
    exact hT k
  obtain ⟨h1, h2⟩ := FlatPiece.split_integral measurableSet_Ico hR hV hb
  have h3 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun X => indicator_nonneg (fun _ _ => zero_le_one) _) h1 1
  rw [one_mul] at h3
  refine ⟨toMeasurable (iidLaw μ n) _, measurableSet_toMeasurable _ _, ?_, fun X hX hx => hX
    (subset_toMeasurable _ {X | (1 : ℝ) ≤ V _ (OracleCount.sub a (b - a) (inside X (Ico a b)) X)}
      ?_)⟩
  · rw [measureReal_def, measure_toMeasurable]
    exact h3.trans h2
  · exact (indicator_of_mem (subset_toMeasurable _ _ hx) (fun _ => (1 : ℝ))).ge

/-! ## Statements up to a small probability -/

theorem Usually.and {η η' : ℝ} {P Q : ∀ n : ℕ, (Fin n → ℝ) → List Knot → Set ℝ → ℝ → Prop}
    (h1 : Usually h J η P) (h2 : Usually h J η' Q) :
    Usually h J (η + η') fun n X s S p => P n X s S p ∧ Q n X s S p := by
  filter_upwards [h1, h2] with n ⟨S, m1, a1, b1⟩ ⟨T, m2, a2, b2⟩
  exact ⟨S ∪ T, m1.union m2, (measureReal_union_le _ _).trans (add_le_add a1 a2),
    fun X hX s hs k => ⟨b1 X (fun h => hX (.inl h)) s hs k, b2 X (fun h => hX (.inr h)) s hs k⟩⟩

/-- The statement may be weakened for large `n`, for the intervals `J k`. -/
theorem Usually.mono {η η' : ℝ} {P Q : ∀ n : ℕ, (Fin n → ℝ) → List Knot → Set ℝ → ℝ → Prop}
    (h1 : Usually h J η P) (hη : η ≤ η') (h2 : ∀ᶠ n : ℕ in atTop, ∀ X s,
      Gap.IsBest (bumped h J n) (Icc 0 1) X s → ∀ k,
        P n X s (J k) ((law h).real (J k)) → Q n X s (J k) ((law h).real (J k))) :
    Usually h J η' Q := by
  filter_upwards [h1, h2] with n ⟨S, m1, a1, b1⟩ h3
  exact ⟨S, m1, a1.trans hη, fun X hX s hs k => h3 X s hs k (b1 X hX s hs k)⟩

/-- A bad event for each interval gives one for all. -/
theorem usually_of_each {η : ℝ} (hη : 0 ≤ η)
    {P : ∀ n : ℕ, (Fin n → ℝ) → List Knot → Set ℝ → ℝ → Prop}
    (h1 : ∀ k, ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
      (samples (bumped h J n) n).real S ≤ η / (K + 1) ∧
      ∀ X ∉ S, ∀ s, P n X s (J k) ((law h).real (J k))) : Usually h J η P := by
  filter_upwards [eventually_all.2 h1] with n hn
  choose S m a b using hn
  refine ⟨⋃ k, S k, .iUnion m, ?_, fun X hX s _ k => b k X (fun h => hX (mem_iUnion.2 ⟨k, h⟩)) s⟩
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    a k).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-! ## Counting bins in parts -/

/-- The bins in two parts of an interval that do not meet. -/
theorem inside_two {A S T : Set ℝ} (hS : S ⊆ A) (hT : T ⊆ A) (h : Disjoint S T) :
    ∀ s : List Knot, Rest.inside S s + Rest.inside T s ≤ Rest.inside A s
  | [] => by simp [Rest.inside]
  | [_] => by simp [Rest.inside]
  | p :: q :: s => by
    have ih := inside_two hS hT h (q :: s)
    have h1 : ¬(p.1 ∈ S ∧ p.1 ∈ T) := fun h' => disjoint_left.1 h h'.1 h'.2
    simp only [Rest.inside]
    split_ifs with a b c c b c c
    · exact absurd ⟨a.2.1, b.2.1⟩ h1
    · exact absurd ⟨a.2.1, b.2.1⟩ h1
    · omega
    · exact absurd ⟨a.1, hS a.2.1, hS a.2.2⟩ c
    · omega
    · exact absurd ⟨b.1, hT b.2.1, hT b.2.2⟩ c
    · omega
    · omega

/-- The bins of an interval in three parts. At most two bins lie in no part. -/
theorem inside_three {s : List Knot} (hs : Steps s) {a b c d : ℝ} (h1 : a ≤ b) (h2 : b < c)
    (h3 : c ≤ d) : Rest.inside (Icc a b) s + Rest.inside (Icc c d) s ≤ Rest.inside (Icc a d) s ∧
      Rest.inside (Icc a d) s ≤ Rest.inside (Icc a b) s + Rest.inside (Icc b c) s +
        Rest.inside (Icc c d) s + 2 := by
  constructor
  · refine inside_two (Icc_subset_Icc le_rfl (h2.le.trans h3))
      (Icc_subset_Icc (h1.trans h2.le) le_rfl) (disjoint_left.2 fun x hx hy => ?_) s
    linarith [hx.2, hy.1]
  · have e1 := Last.inside_union hs (A := Icc a d) (S := Icc a b) (T := Icc b d) (x := b)
      (fun y hy h => ⟨hy.1, h⟩) fun y hy h => ⟨h, hy.2⟩
    have e2 := Last.inside_union hs (A := Icc b d) (S := Icc b c) (T := Icc c d) (x := c)
      (fun y hy h => ⟨hy.1, h⟩) fun y hy h => ⟨h, hy.2⟩
    omega

end TwoNormal
