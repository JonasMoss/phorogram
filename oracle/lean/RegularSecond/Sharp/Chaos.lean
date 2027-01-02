module

public import RegularSecond.Sharp.Khintchine

/-! # Odd sums and odd bilinear sums are not small on average

`swapAt` exchanges a chosen set of coordinates by a measure preserving involution. An odd kernel
then carries independent random signs, and Khintchine's inequality applies. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {E ι κ : Type*} [MeasurableSpace E] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {μ : Measure E} [IsProbabilityMeasure μ] {σ : E → E}

def swapAt (σ : E → E) (e : ι → Bool) (ω : ι → E) : ι → E :=
  fun i => if e i then ω i else σ (ω i)

omit [DecidableEq ι] in
theorem swapAt_mp (hσ : MeasurePreserving σ μ μ) (e : ι → Bool) :
    MeasurePreserving (swapAt σ e) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ => μ) := by
  refine measurePreserving_pi (fun _ => μ) (fun _ => μ)
    (f := fun i x => if e i then x else σ x) fun i => ?_
  by_cases h : e i
  · simpa [h] using! MeasurePreserving.id μ
  · simpa [h] using hσ

theorem integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

theorem mp_integral {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {ν : Measure Ω}
    {ν' : Measure Ω'} {f : Ω → Ω'} (h : MeasurePreserving f ν ν') {g : Ω' → ℝ}
    (hg : Measurable g) : ∫ x, g (f x) ∂ν = ∫ y, g y ∂ν' := by
  rw [← h.map_eq, integral_map_of_stronglyMeasurable h.measurable hg.stronglyMeasurable]

/-- The signs come for free. -/
theorem root_le_integral_abs (hσ : MeasurePreserving σ μ μ) {g : E → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) (hodd : ∀ x, g (σ x) = -g x) :
    ∫ ω : ι → E, √(∑ i, g (ω i) ^ 2) ∂Measure.pi (fun _ => μ) ≤
      2 * ∫ ω : ι → E, |∑ i, g (ω i)| ∂Measure.pi (fun _ => μ) := by
  set P := Measure.pi fun _ : ι => μ
  have hm : Measurable fun ω : ι → E => |∑ i, g (ω i)| := by fun_prop
  have hs (e : ι → Bool) : ∫ ω, |∑ i, sg (e i) * g (ω i)| ∂P = ∫ ω, |∑ i, g (ω i)| ∂P := by
    rw [← mp_integral (swapAt_mp hσ e) hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    refine congrArg abs (Finset.sum_congr rfl fun i _ => ?_)
    by_cases h : e i <;> simp [swapAt, sg, h, hodd]
  have hi (e : ι → Bool) : Integrable (fun ω : ι → E => |∑ i, sg (e i) * g (ω i)|) P := by
    refine integrable_of_bdd (by fun_prop) (B := ∑ _i : ι, B) fun ω => ?_
    rw [abs_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases h : e i <;> simp [sg, h, hB]
  have h0 : ∫ ω, (2:ℝ) ^ Fintype.card ι * √(∑ i, g (ω i) ^ 2) ∂P ≤
      ∫ ω, 2 * ∑ e : ι → Bool, |∑ i, sg (e i) * g (ω i)| ∂P :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
      ((integrable_finsetSum _ fun e _ => hi e).const_mul 2)
      (Filter.Eventually.of_forall fun ω => khintchine fun i => g (ω i))
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun e _ => hi e] at h0
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, nsmul_eq_mul] at h0
  push_cast at h0
  have h2 : (0:ℝ) < 2 ^ Fintype.card ι := by positivity
  nlinarith

/-- The number of coordinates in A. -/
def hitCount (A : Set E) (ω : ι → E) : ℝ := ∑ i, A.indicator (fun _ => (1:ℝ)) (ω i)

omit [DecidableEq ι] in
theorem measurable_hitCount {A : Set E} (hA : MeasurableSet A) :
    Measurable (hitCount A : (ι → E) → ℝ) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.indicator hA).comp (measurable_pi_apply i)

omit [DecidableEq ι] [MeasurableSpace E] in
theorem hitCount_nonneg (A : Set E) (ω : ι → E) : 0 ≤ hitCount A ω :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

omit [DecidableEq ι] [MeasurableSpace E] in
theorem hitCount_le (A : Set E) (ω : ι → E) : hitCount A ω ≤ Fintype.card ι := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
    (by simp : ∑ _i : ι, (1:ℝ) = Fintype.card ι)
  exact indicator_le_self' (fun _ _ => zero_le_one) _

omit [DecidableEq ι] in
theorem integral_ind {A : Set E} (hA : MeasurableSet A) (i : ι) :
    ∫ ω : ι → E, A.indicator (fun _ => (1:ℝ)) (ω i) ∂Measure.pi (fun _ => μ) = μ.real A := by
  rw [mp_integral (measurePreserving_eval (fun _ : ι => μ) i) (measurable_const.indicator hA),
    integral_indicator_const _ hA]
  simp

omit [DecidableEq ι] in
theorem integral_ind_mul {A : Set E} (hA : MeasurableSet A) {i j : ι} (hij : i ≠ j) :
    ∫ ω : ι → E, A.indicator (fun _ => (1:ℝ)) (ω i) * A.indicator (fun _ => (1:ℝ)) (ω j)
      ∂Measure.pi (fun _ => μ) = μ.real A ^ 2 := by
  have hm : Measurable (A.indicator fun _ => (1:ℝ)) := measurable_const.indicator hA
  have h := ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => μ)
    (X := fun _ => A.indicator fun _ => (1:ℝ)) fun _ => hm.aemeasurable
  have h2 := (h.indepFun hij).integral_fun_mul_eq_mul_integral
    (hm.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hm.comp (measurable_pi_apply j)).aestronglyMeasurable
  rw [h2, integral_ind hA, integral_ind hA, sq]

/-- A binomial count with mean at least one has a root of the expected size. -/
theorem root_count {A : Set E} (hA : MeasurableSet A) {q : ℝ} (hq : q ≤ μ.real A)
    (h1 : 1 ≤ Fintype.card ι * q) :
    √(Fintype.card ι * q) ≤ 2 * ∫ ω : ι → E, √(hitCount A ω) ∂Measure.pi (fun _ => μ) := by
  set P := Measure.pi fun _ : ι => μ
  set M : ℝ := Fintype.card ι * μ.real A with hM
  have hqM : Fintype.card ι * q ≤ M :=
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have hM1 : 1 ≤ M := h1.trans hqM
  have hm := measurable_hitCount (ι := ι) hA
  have hb (ω : ι → E) : |hitCount A ω| ≤ Fintype.card ι := by
    rw [abs_of_nonneg (hitCount_nonneg A ω)]; exact hitCount_le A ω
  have i1 : Integrable (hitCount A) P := integrable_of_bdd hm hb
  have i2 : Integrable (fun ω => hitCount A ω ^ 2) P :=
    integrable_of_bdd (hm.pow_const 2) (B := (Fintype.card ι : ℝ) ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
  have i3 : Integrable (fun ω => √(hitCount A ω)) P :=
    integrable_of_bdd hm.sqrt (B := √(Fintype.card ι)) fun ω => by
      rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_sqrt (hitCount_le A ω)
  have ib (i : ι) : Integrable (fun ω : ι → E => A.indicator (fun _ => (1:ℝ)) (ω i)) P :=
    integrable_of_bdd ((measurable_const.indicator hA).comp (measurable_pi_apply i)) (B := 1)
      fun ω => by by_cases h : ω i ∈ A <;> simp [h]
  have ibb (i j : ι) : Integrable (fun ω : ι → E =>
      A.indicator (fun _ => (1:ℝ)) (ω i) * A.indicator (fun _ => (1:ℝ)) (ω j)) P :=
    integrable_of_bdd (((measurable_const.indicator hA).comp (measurable_pi_apply i)).mul
      ((measurable_const.indicator hA).comp (measurable_pi_apply j))) (B := 1)
      fun ω => by by_cases h : ω i ∈ A <;> by_cases h' : ω j ∈ A <;> simp [h, h']
  have e1 : ∫ ω, hitCount A ω ∂P = M := by
    simp only [hitCount]
    rw [integral_finsetSum _ fun i _ => ib i]
    simp only [integral_ind hA, P]
    simp [hM]
  have e2 : ∫ ω, hitCount A ω ^ 2 ∂P ≤ M ^ 2 + M := by
    simp only [hitCount, sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ibb i j]
    have h3 (i : ι) : ∫ ω, ∑ j, A.indicator (fun _ => (1:ℝ)) (ω i) *
        A.indicator (fun _ => (1:ℝ)) (ω j) ∂P ≤ M * μ.real A + μ.real A := by
      rw [integral_finsetSum _ fun j _ => ibb i j]
      calc _ ≤ ∑ j : ι, (μ.real A ^ 2 + if i = j then μ.real A else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases h : i = j
            · subst h
              rw [ite_eq_left rfl]
              have : ∀ ω : ι → E, A.indicator (fun _ => (1:ℝ)) (ω i) *
                  A.indicator (fun _ => (1:ℝ)) (ω i) = A.indicator (fun _ => (1:ℝ)) (ω i) :=
                fun ω => by by_cases h : ω i ∈ A <;> simp [h]
              simp only [this, P, integral_ind hA]
              nlinarith [sq_nonneg (μ.real A)]
            · rw [ite_eq_right h, add_zero, integral_ind_mul hA h]
        _ = _ := by rw [Finset.sum_add_distrib]; simp [hM]; ring
    refine (Finset.sum_le_sum fun i _ => h3 i).trans_eq ?_
    simp [hM]; ring
  refine (sqrt_le_sqrt hqM).trans ?_
  have hr : 0 < √M := sqrt_pos.mpr (by linarith)
  have hr2 : √M ^ 2 = M := sq_sqrt (by linarith)
  have h4 : ∫ ω, (3 * hitCount A ω * M - hitCount A ω ^ 2) / (2 * √M ^ 3) ∂P ≤
      ∫ ω, √(hitCount A ω) ∂P := by
    refine integral_mono ((((i1.const_mul 3).mul_const M).sub i2).div_const _) i3 fun ω => ?_
    have := abs_ge_quartic (u := √(hitCount A ω)) hr
    have h5 := sq_sqrt (hitCount_nonneg A ω)
    rwa [abs_of_nonneg (sqrt_nonneg _), show √(hitCount A ω) ^ 4 =
      (√(hitCount A ω) ^ 2) ^ 2 by ring,
      h5, hr2] at this
  rw [integral_div, integral_sub ((i1.const_mul 3).mul_const M) i2, integral_mul_const,
    integral_const_mul, e1] at h4
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have e3 : √M * (2 * √M ^ 3) = 2 * M ^ 2 := by
    rw [show √M * (2 * √M ^ 3) = 2 * (√M ^ 2) ^ 2 by ring, hr2]
  rw [e3]
  nlinarith

end OracleCount.RegularSecond
