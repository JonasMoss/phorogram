module

public import RegularSecond.Half.Gain
public import Count.Splitting
public import Count.Condition

/-! # One cell of the mesh

All grids in a cell of the mesh share the cores of their bins. The total gain is at most the gain of
the cores plus a multiple of the number of observations outside them. In the Poisson model all these
counts are independent, so the sum has an exponential tail. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

theorem poisson_exp (r : ℝ≥0) {u : ℝ} (hu : u ≤ 1) :
    Integrable (fun k : ℕ => exp (u * k)) (poissonMeasure r) ∧
    (∫ k : ℕ, exp (u * k) ∂poissonMeasure r) ≤ exp (2 * r) := by
  have hs : HasSum (fun k : ℕ => exp (-(r:ℝ)) * ((r * exp u) ^ k / k.factorial))
      (exp (-(r:ℝ)) * exp (r * exp u)) := by
    have := NormedSpace.expSeries_div_hasSum_exp ((r:ℝ) * exp u)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have he (k : ℕ) : exp (-(r:ℝ)) * r ^ k / k.factorial * exp (u * k) =
      exp (-(r:ℝ)) * ((r * exp u) ^ k / k.factorial) := by
    rw [mul_pow, ← exp_natCast_mul, mul_comm u]; ring
  have hi : Integrable (fun k : ℕ => exp (u * k)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hs.summable.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_exp, he]
  refine ⟨hi, ?_⟩
  rw [integral_poissonMeasure' hi]
  simp only [smul_eq_mul, he]
  rw [hs.tsum_eq, ← exp_add, exp_le_exp]
  have h1 : exp u ≤ 3 := (exp_le_exp.mpr hu).trans (by linarith [exp_one_lt_d9])
  nlinarith [r.coe_nonneg]

variable {ι : Type*} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Gain of the cores C j, plus the charge for observations in O. -/
def coreSum (μ : Measure ℝ) (n : ℕ) (J : Finset ι) (C : ι → Set ℝ) (O : Set ℝ) (m : ℝ)
    (w : Batch) : ℝ :=
  ∑ j ∈ J, binGain (n * μ.real (C j)) (countIn (C j) w) + 2 * m * countIn O w

omit [IsProbabilityMeasure μ] in
theorem measurable_coreSum {n : ℕ} {J : Finset ι} {C : ι → Set ℝ} {O : Set ℝ} {m : ℝ}
    (hC : ∀ j, MeasurableSet (C j)) (hO : MeasurableSet O) :
    Measurable (coreSum μ n J C O m) := by
  refine (Finset.measurable_sum _ fun j _ => ?_).add ?_
  · exact (measurable_of_countable (binGain (n * μ.real (C j)))).comp (measurable_countIn (hC j))
  · exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_countIn hO)).const_mul _

theorem coreSum_mgf {n : ℕ} {J : Finset ι} {C : ι → Set ℝ} {O : Set ℝ} {m L t : ℝ}
    (hC : ∀ j, MeasurableSet (C j)) (hO : MeasurableSet O)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (C i) (C j)) (hCO : ∀ j ∈ J, Disjoint (C j) O)
    (hm0 : 0 ≤ m) (hm : ∀ j ∈ J, n * μ.real (C j) ≤ m) (hL : ∑ j ∈ J, n * μ.real (C j) ≤ L)
    (hOm : n * μ.real O ≤ 1) (ht : 0 ≤ t) (htm : 2 * t * m ≤ 1) :
    Integrable (fun w => exp (t * coreSum μ n J C O m w)) (poissonSample μ (n : ℝ≥0)) ∧
    mgf (coreSum μ n J C O m) (poissonSample μ (n : ℝ≥0)) t ≤ exp (2 * t ^ 2 * (m * L) + 2) := by
  classical
  set P := poissonSample μ (n : ℝ≥0)
  let S : Option J → Set ℝ := fun o => o.elim O fun j => C j
  let G : Option J → ℕ → ℝ := fun o =>
    o.elim (fun k => 2 * m * k) fun j => binGain (n * μ.real (C j))
  have hS : ∀ o, MeasurableSet (S o) := by rintro (_ | j); exacts [hO, hC j]
  have hdS : Pairwise fun i j => Disjoint (S i) (S j) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact (hCO j j.2).symm
    · exact hCO i i.2
    · exact hd i i.2 j j.2 fun h => hij (congrArg some (Subtype.ext h))
  let Z : Option J → Batch → ℝ := fun o w => G o (countIn (S o) w)
  have hGm (o) : Measurable (G o) := measurable_of_countable _
  have hZm (o) : Measurable (Z o) := (hGm o).comp (measurable_countIn (hS o))
  have hind : iIndepFun Z P := (countIn_independent μ (n : ℝ≥0) hS hdS).comp G hGm
  have hsum : coreSum μ n J C O m = ∑ o, Z o := by
    funext w
    simp only [Finset.sum_apply, Fintype.sum_option, coreSum, Z, G, S, Option.elim]
    rw [add_comm, ← Finset.sum_coe_sort J]
  have hrate (A : Set ℝ) : (((n : ℝ≥0) * (μ A).toNNReal : ℝ≥0) : ℝ) = n * μ.real A := by
    simp [measureReal_def, ENNReal.toReal]
  have hmgf (o : Option J) : Integrable (fun w => exp (t * Z o w)) P ∧
      mgf (Z o) P t ≤ exp (o.elim 2 fun j => 2 * t ^ 2 * (m * (n * μ.real (C j)))) := by
    have hlaw := countIn_law μ (n : ℝ≥0) (hS o)
    have hmm : AEStronglyMeasurable (fun k => exp (t * G o k)) (P.map (countIn (S o))) :=
      (measurable_of_countable _).aestronglyMeasurable
    have hc := (measurable_countIn (hS o)).aemeasurable (μ := P)
    have key : Integrable (fun k => exp (t * G o k))
        (poissonMeasure ((n : ℝ≥0) * (μ (S o)).toNNReal)) ∧
        (∫ k, exp (t * G o k) ∂poissonMeasure ((n : ℝ≥0) * (μ (S o)).toNNReal)) ≤
          exp (o.elim 2 fun j => 2 * t ^ 2 * (m * (n * μ.real (C j)))) := by
      rcases o with _ | j
      · obtain ⟨h1, h2⟩ := poisson_exp ((n : ℝ≥0) * (μ O).toNNReal) htm
        have e (k : ℕ) : 2 * t * m * k = t * (2 * m * k) := by ring
        simp only [e] at h1 h2
        refine ⟨h1, h2.trans (exp_le_exp.mpr ?_)⟩
        rw [hrate]
        change _ ≤ (2:ℝ)
        linarith
      · have h0 := hrate (C j)
        have hj := hm j j.2
        have hp : 0 ≤ n * μ.real (C j) := by positivity
        obtain ⟨h1, h2⟩ := binGain_mgf (r := (n : ℝ≥0) * (μ (C j)).toNNReal) ht
          (by rw [h0]; nlinarith)
        rw [h0] at h1 h2
        refine ⟨h1, h2.trans (exp_le_exp.mpr ?_)⟩
        change _ ≤ 2 * t ^ 2 * (m * (n * μ.real (C j)))
        have := mul_le_mul_of_nonneg_right hj hp
        have h3 : 0 ≤ 2 * t ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h3]
    rw [← hlaw] at key
    refine ⟨(integrable_map_measure hmm hc).mp key.1, ?_⟩
    have := key.2
    rwa [integral_map hc hmm] at this
  constructor
  · rw [hsum]
    exact hind.integrable_exp_mul_sum hZm fun o _ => (hmgf o).1
  · rw [hsum, hind.mgf_sum hZm]
    refine (Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun o _ => (hmgf o).2).trans ?_
    rw [← exp_sum, exp_le_exp, Fintype.sum_option]
    simp only [Option.elim]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_coe_sort J fun j => n * μ.real (C j)]
    have := mul_le_mul_of_nonneg_left hL hm0
    have h3 : 0 ≤ 2 * t ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left this h3]

end OracleCount.RegularSecond
