module
public import HaarRisk.CartBridge
public import HaarRisk.CartCap
import Mathlib.Tactic

/-! # Perfect pruning across any number of matched blocks

A block may be left alone, split at the middle-half CART winner, or
included in a larger leaf. No independence between pruning decisions
or between blocks is used. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart
open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
  {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- Integrate also over the endpoint difference. The outside randomness
may include other blocks, and can be used to break ties. -/
theorem mix (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (d : Γ → ℝ) (s z : Γ × ℝ × Ω → ℝ) (hs : Measurable s) (hz : Measurable z)
    (hb : ∀ v, 0.866 ≤ s v ∧ s v ≤ 1)
    (hw : ∀ g a, ∀ᵐ ω ∂P, Wins W a (d g) ω (s (g,a,ω)) (z (g,a,ω))) :
    1.006 ≤ ∫ v, remainder (s v) (z v) ∂Q.prod (centerLaw.prod P) := by
  let R := fun v => remainder (s v) (z v)
  have hr : ∀ v, R v ∈ Icc 0 3 := fun v => remainder_range (hb v).1 (hb v).2
  have hi : Integrable R (Q.prod (centerLaw.prod P)) := by
    refine (integrable_const (3:ℝ)).mono' (by unfold R remainder; fun_prop) ?_
    exact .of_forall fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (hr v).1]; exact (hr v).2
  rw [integral_prod _ hi]
  have h := integral_mono (integrable_const (μ := Q) (1.006:ℝ)) hi.integral_prod_left
    (fun g => (middle_half hW hc h0 (d g) (fun v => s (g,v)) (fun v => z (g,v))
      (by fun_prop) (by fun_prop) (fun v => hb (g,v)) (hw g)).le)
  simpa [R] using h

/-- Lower certificate for each block. R is the perfectly pruned remainder,
X the standardized total increment of the block. -/
def credit (X R : ℝ) := min 12 (X^2) + 1 + R

theorem block (X R : Θ → ℝ) (hx : HasLaw X (gaussianReal 0 1) ν)
    (hr : Measurable R) (hb : ∀ v, R v ∈ Icc 0 3)
    (hk : 1.006 ≤ ∫ v, R v ∂ν) :
    Integrable (fun v => credit (X v) (R v)) ν ∧
    3.001 < ∫ v, credit (X v) (R v) ∂ν := by
  have hi : Integrable R ν :=
    (integrable_const (3:ℝ)).mono' hr.aestronglyMeasurable
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hb v).1]; exact (hb v).2)
  have hj : Integrable (fun v => min 12 ((X v)^2)) ν := by
    have := hx.aemeasurable
    refine (integrable_const (12:ℝ)).mono' (by fun_prop) ?_
    exact .of_forall fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact min_le_left _ _
  have hm := hx.integral_comp (f := fun x : ℝ => min 12 (x^2)) (by fun_prop)
  simp only [Function.comp_def] at hm
  refine ⟨(hj.add (integrable_const _)).add hi, ?_⟩
  unfold credit
  have hj1 : Integrable (fun v => min 12 ((X v)^2) + 1) ν := hj.add (integrable_const _)
  rw [integral_add hj1 hi, integral_add hj (integrable_const _), hm]
  simp only [integral_const,probReal_univ,one_smul]
  linarith [clipped]

variable {ι : Type*} [DecidableEq ι]

/-- An unmerged block costs at least X²+1+R. A leaf merging k ≥ 2
blocks costs at least its bias 4k³. Joins add the costs. -/
inductive Pruning (X R : ι → ℝ) : Finset ι → ℝ → Prop
  | single (i : ι) {c : ℝ} (pay : X i ^ 2 + 1 + R i ≤ c) : Pruning X R {i} c
  | merge (S : Finset ι) (h : 2 ≤ S.card) {c : ℝ} (pay : 4*(S.card:ℝ)^3 ≤ c) :
      Pruning X R S c
  | join {S T : Finset ι} {c e : ℝ} (dis : Disjoint S T)
      (l : Pruning X R S c) (r : Pruning X R T e) : Pruning X R (S ∪ T) (c+e)

theorem Pruning.bound {X R : ι → ℝ} {S : Finset ι} {c : ℝ}
    (h : Pruning X R S c) (hb : ∀ i, R i ≤ 3) :
    ∑ i ∈ S, credit (X i) (R i) ≤ c := by
  induction h with
  | single i pay =>
    rw [Finset.sum_singleton]
    exact le_trans (by unfold credit; gcongr; exact min_le_right _ _) pay
  | merge S h pay =>
    have hh : (2:ℝ) ≤ S.card := by exact_mod_cast h
    calc
      _ ≤ ∑ _i ∈ S, (16:ℝ) := Finset.sum_le_sum fun i _ => by
        unfold credit
        linarith [hb i,min_le_left (12:ℝ) (X i ^ 2)]
      _ ≤ 4*(S.card:ℝ)^3 := by
        rw [Finset.sum_const,nsmul_eq_mul]
        nlinarith [mul_nonneg (show 0 ≤ (S.card:ℝ) by positivity)
          (show 0 ≤ (S.card:ℝ)^2 - 4 by nlinarith)]
      _ ≤ _ := pay
  | join dis _ _ hl hr => rw [Finset.sum_union dis]; exact add_le_add hl hr

/-- For a full sample path, take any pruning, even an oracle's. Each R i
needs only the local marginal bound from 'mix'. The equal bins cost 3 per block. -/
theorem blocks (S : Finset ι) (hne : S.Nonempty) (X R : ι → Θ → ℝ)
    (hx : ∀ i, HasLaw (X i) (gaussianReal 0 1) ν)
    (hr : ∀ i, Measurable (R i)) (hb : ∀ i v, R i v ∈ Icc 0 3)
    (hk : ∀ i, 1.006 ≤ ∫ v, R i v ∂ν)
    (C : Θ → ℝ) (hi : Integrable C ν)
    (hp : ∀ᵐ v ∂ν, Pruning (fun i => X i v) (fun i => R i v) S (C v)) :
    (S.card:ℝ)*3.001 < ∫ v, C v ∂ν := by
  have h i := block (X i) (R i) (hx i) (hr i) (hb i) (hk i)
  let f := fun i v => credit (X i v) (R i v)
  have hf : ∀ i ∈ S, Integrable (f i) ν := fun i _ => (h i).1
  calc
    _ = ∑ _i ∈ S, (3.001:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ < ∑ i ∈ S, ∫ v, f i v ∂ν := Finset.sum_lt_sum_of_nonempty hne fun i _ => (h i).2
    _ = ∫ v, ∑ i ∈ S, f i v ∂ν := (integral_finsetSum S hf).symm
    _ ≤ _ := integral_mono_ae (integrable_finsetSum S hf) hi
      (hp.mono fun v hv => hv.bound (fun i => (hb i v).2))

/-- Complete comparison in bridge coordinates. For each i, Y i generates
the same experiment, exposing the independent center and innovation of
block i. The chosen scale and signed standardized noise only need to win
the empirical contest there, even if tie-breaking uses the whole sample. -/
theorem middle_half_blocks (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (S : Finset ι) (hne : S.Nonempty) (X s z : ι → Θ → ℝ)
    (hx : ∀ i, HasLaw (X i) (gaussianReal 0 1) ν)
    (hs : ∀ i, Measurable (s i)) (hz : ∀ i, Measurable (z i))
    (hb : ∀ i v, 0.866 ≤ s i v ∧ s i v ≤ 1)
    (Y : ι → Γ × ℝ × Ω → Θ) (d : ι → Γ → ℝ)
    (hy : ∀ i, Measurable (Y i)) (hl : ∀ i, HasLaw (Y i) ν (Q.prod (centerLaw.prod P)))
    (hw : ∀ i g a, ∀ᵐ ω ∂P, Wins W a (d i g) ω
      (s i (Y i (g,a,ω))) (z i (Y i (g,a,ω))))
    (C : Θ → ℝ) (hi : Integrable C ν)
    (hp : ∀ᵐ v ∂ν, Pruning (fun i => X i v)
      (fun i => remainder (s i v) (z i v)) S (C v)) :
    (S.card:ℝ)*3.001 < ∫ v, C v ∂ν := by
  let R := fun i v => remainder (s i v) (z i v)
  have hr (i : ι) : Measurable (R i) := by unfold R remainder; fun_prop
  apply blocks S hne X R hx hr (fun i v => remainder_range (hb i v).1 (hb i v).2) _ C hi hp
  intro i
  rw [← (hl i).integral_comp (hr i).aestronglyMeasurable]
  exact mix hW hc h0 (d i) (s i ∘ Y i) (z i ∘ Y i) ((hs i).comp (hy i))
    ((hz i).comp (hy i)) (fun v => hb i (Y i v)) (hw i)

end OracleCount.Cart
