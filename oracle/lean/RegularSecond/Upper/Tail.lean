module

public import RegularSecond.LowerTail
public import RegularSecond.Half.Gain
public import Count.Splitting
public import Count.Condition
public import Count.Moments

/-! # The lower tail of the noise on fixed disjoint sets

With independent Poisson counts, `lower_tail` applies. Conditioning on the total costs a factor of
order √n. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Upper

/-- The shortfall of the squared deviation of a count N with mean l. -/
def short (l : ℝ) (N : ℕ) : ℝ := l - (N - l) ^ 2

theorem short_le (l : ℝ) (N : ℕ) : short l N ≤ l := by
  unfold short; linarith [sq_nonneg ((N:ℝ) - l)]

/-- Extra observations and a slightly larger bin cost little. -/
theorem short_add_le {l l' : ℝ} (h0 : 0 ≤ l') (h : l' ≤ l) (N e : ℕ) :
    short l (N + e) ≤ short l' N + 2 * l * e + (l - l') * (2 * N + 1) := by
  unfold short
  push_cast
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_nonneg hN he, mul_nonneg (sub_nonneg.mpr h) h0, sq_nonneg ((e:ℝ)),
    mul_nonneg (sub_nonneg.mpr h) (h0.trans h)]

variable {r : ℝ≥0}

/-- Second moment of the squared deviation. -/
theorem poisson_dev (r : ℝ≥0) :
    MemLp (fun k : ℕ => ((k:ℝ) - r) ^ 2) 2 (poissonMeasure r) ∧
    (∫ k, (((k:ℝ) - r) ^ 2) ^ 2 ∂poissonMeasure r) ≤ 6 * (r:ℝ) ^ 2 + 2 * r := by
  obtain ⟨i1, i2, e1, e2⟩ := poisson_centered r
  obtain ⟨_, j2, _, j⟩ := binGain_moments r
  have i3 : Integrable (fun k : ℕ => ((k:ℝ) - r) ^ 2 + 2 * r * ((k:ℝ) - r) + (r:ℝ) ^ 2)
      (poissonMeasure r) := (i2.add (i1.const_mul _)).add (integrable_const _)
  have i4 : Integrable (fun k : ℕ => ((k:ℝ) - r) ^ 2 + 2 * r * ((k:ℝ) - r))
      (poissonMeasure r) := i2.add (i1.const_mul _)
  have hle (k : ℕ) : (((k:ℝ) - r) ^ 2) ^ 2 ≤
      2 * (((k:ℝ) - r) ^ 2 + 2 * r * ((k:ℝ) - r) + (r:ℝ) ^ 2) + 2 * binGain r k ^ 2 := by
    unfold binGain
    nlinarith [sq_nonneg ((k:ℝ) + (k - ((k:ℝ) - r) ^ 2))]
  have i5 := (i3.const_mul 2).add (j2.const_mul 2)
  have hi : Integrable (fun k : ℕ => (((k:ℝ) - r) ^ 2) ^ 2) (poissonMeasure r) :=
    i5.mono' (measurable_of_countable _).aestronglyMeasurable (.of_forall fun k => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle k)
  refine ⟨(memLp_two_iff_integrable_sq
    (measurable_of_countable _).aestronglyMeasurable).mpr hi, ?_⟩
  refine (integral_mono hi i5 hle).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (i3.const_mul 2) (j2.const_mul 2), integral_const_mul, integral_const_mul, j,
    integral_add i4 (integrable_const _), integral_add i2 (i1.const_mul _), integral_const_mul,
    e1, e2]
  simp
  ring

/-- Three observations in a set with small mean r are unlikely. -/
theorem poisson_three (r : ℝ≥0) : (poissonMeasure r).real {k | 3 ≤ k} ≤ (r:ℝ) ^ 3 := by
  let p := fun n : ℕ => exp (-(r:ℝ)) * r ^ n / (n.factorial:ℝ)
  have hp : HasSum p 1 := by
    have h := hasSum_integral_poissonMeasure (r := r) (f := fun _ => (1:ℝ)) (integrable_const _)
    simpa [p] using h
  have hi : Integrable ({k : ℕ | 3 ≤ k}.indicator fun _ => (1:ℝ)) (poissonMeasure r) :=
    (integrable_const _).indicator (MeasurableSet.of_discrete)
  have h := hasSum_integral_poissonMeasure hi
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one] at h
  have h3 := (hasSum_nat_add_iff' 3).mpr h
  have hz : ∑ i ∈ Finset.range 3, (exp (-(r:ℝ)) * r ^ i / (i.factorial:ℝ)) •
      ({k : ℕ | 3 ≤ k}.indicator (fun _ => (1:ℝ)) i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ 3 ≤ i := by simpa using hi
    simp [this]
  rw [hz, sub_zero] at h3
  have h4 := hasSum_le (fun k => ?_) h3 (hp.mul_left ((r:ℝ) ^ 3))
  · simpa using h4
  · have h5 : (k.factorial:ℝ) ≤ (k + 3).factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h6 : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    simp only [mem_ofPred_eq, Nat.le_add_left, indicator_of_mem, smul_eq_mul, mul_one, p]
    rw [pow_add, show exp (-(r:ℝ)) * ((r:ℝ) ^ k * r ^ 3) = r ^ 3 * (exp (-(r:ℝ)) * r ^ k) by ring,
      mul_div_assoc]
    gcongr

variable {ι : Type} {μ : Measure ℝ}

/-- The core sum. -/
def coreShort (μ : Measure ℝ) (n : ℕ) (J : Finset ι) (C : ι → Set ℝ) (w : ι → ℝ) (b : Batch) : ℝ :=
  ∑ j ∈ J, w j * short (n * μ.real (C j)) (countIn (C j) b)

theorem measurable_coreShort {n : ℕ} {J : Finset ι} {C : ι → Set ℝ} {w : ι → ℝ}
    (hC : ∀ j, MeasurableSet (C j)) : Measurable (coreShort μ n J C w) :=
  Finset.measurable_sum _ fun j _ =>
    ((measurable_of_countable (short (n * μ.real (C j)))).comp (measurable_countIn (hC j))).const_mul _

theorem coreShort_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} {J : Finset ι}
    {C : ι → Set ℝ} {w : ι → ℝ} {V t : ℝ} (hC : ∀ j, MeasurableSet (C j))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (C i) (C j)) (hw : ∀ j, 0 ≤ w j) (hV : 0 < V)
    (hs : ∑ j ∈ J, w j ^ 2 * (6 * (n * μ.real (C j)) ^ 2 + 2 * (n * μ.real (C j))) ≤ V)
    (ht : 0 ≤ t) :
    (poissonSample μ (n:ℝ≥0)).real {b | t ≤ coreShort μ n J C w b} ≤ exp (-(t ^ 2 / (2 * V))) := by
  set P := poissonSample μ (n:ℝ≥0)
  let l (j : ι) : ℝ≥0 := n * (μ (C j)).toNNReal
  have hl (j : ι) : (l j : ℝ) = n * μ.real (C j) := by simp [l, measureReal_def, ENNReal.toReal]
  let Y (j : J) (b : Batch) : ℝ := w j * ((countIn (C j) b : ℝ) - l j) ^ 2
  have hmeas (j : ι) := measurable_countIn (hC j)
  have hind : iIndepFun Y P := by
    have h1 : iIndepFun (fun j : J => countIn (C j)) P := countIn_independent μ _
      (fun j => hC j) fun i j hij => hd i i.2 j j.2 fun h => hij (Subtype.ext h)
    exact h1.comp (fun (j : J) (k : ℕ) => w j * ((k:ℝ) - l j) ^ 2) fun _ => measurable_of_countable _
  have hY (j : J) : Measurable (Y j) :=
    (measurable_of_countable fun k : ℕ => w j * ((k:ℝ) - l j) ^ 2).comp (hmeas j)
  have hlaw (j : ι) : MeasurePreserving (countIn (C j)) P (poissonMeasure (l j)) :=
    ⟨hmeas j, countIn_law μ _ (hC j)⟩
  have hL (j : J) : MemLp (Y j) 2 P :=
    ((poisson_dev (l j)).1.comp_measurePreserving (hlaw j)).const_mul (w j)
  have e1 (j : J) : P[Y j] = w j * l j := by
    have h2 : ∫ b, ((countIn (C j) b : ℝ) - l j) ^ 2 ∂P = l j := by
      have h3 := integral_map (μ := P) (hmeas j).aemeasurable
        (f := fun k : ℕ => ((k:ℝ) - l j) ^ 2) (measurable_of_countable _).aestronglyMeasurable
      rw [(hlaw j).map_eq, (poisson_centered (l j)).2.2.2] at h3
      exact h3.symm
    simp only [Y]
    rw [integral_const_mul, h2]
  have e2 (j : J) : P[fun b => Y j b ^ 2] ≤ w j ^ 2 * (6 * (l j:ℝ) ^ 2 + 2 * l j) := by
    have h2 : ∫ b, (((countIn (C j) b : ℝ) - l j) ^ 2) ^ 2 ∂P ≤ 6 * (l j:ℝ) ^ 2 + 2 * l j := by
      refine le_trans (le_of_eq ?_) (poisson_dev (l j)).2
      rw [← (hlaw j).map_eq,
        integral_map (hmeas j).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    simp only [Y, mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h := lower_tail (s := Finset.univ) hind hY
    (fun j b => mul_nonneg (hw j) (sq_nonneg _)) (fun j _ => hL j) hV
    ((Finset.sum_le_sum fun j _ => e2 j).trans (by
      rw [Finset.univ_eq_attach, Finset.sum_attach J fun j =>
        w j ^ 2 * (6 * (l j:ℝ) ^ 2 + 2 * l j)]
      simpa only [hl] using hs)) ht
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext b
  simp only [mem_ofPred_eq, e1, coreShort, short, Y, ← hl]
  rw [Finset.univ_eq_attach, Finset.sum_attach J fun j => w j * ((countIn (C j) b : ℝ) - l j) ^ 2,
    Finset.sum_attach J fun j => w j * (l j:ℝ)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- **One node of the mesh.** The core sum is large, or three observations are off the cores. -/
theorem node_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {ι : Type} {n : ℕ} {J : Finset ι} {C : ι → Set ℝ} {O : Set ℝ} {w : ι → ℝ} {V t : ℝ}, 0 < n →
    (∀ j, MeasurableSet (C j)) → MeasurableSet O →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (C i) (C j)) → (∀ j, 0 ≤ w j) → 0 < V →
    ∑ j ∈ J, w j ^ 2 * (6 * (n * μ.real (C j)) ^ 2 + 2 * (n * μ.real (C j))) ≤ V → 0 ≤ t →
    MeasurableSet {x : Fin n → ℝ | t ≤ coreShort μ n J C w (draw n x) ∨ 3 ≤ countIn O (draw n x)} ∧
    (iidLaw μ n).real {x | t ≤ coreShort μ n J C w (draw n x) ∨ 3 ≤ countIn O (draw n x)} ≤
      K * √n * (exp (-(t ^ 2 / (2 * V))) + (n * μ.real O) ^ 3) := by
  obtain ⟨K, hK, h⟩ := iid_transfer μ
  refine ⟨K, hK, ?_⟩
  intro ι n J C O w V t hn hC hO hd hw hV hs ht
  have m1 : MeasurableSet {b | t ≤ coreShort μ n J C w b} :=
    measurableSet_le measurable_const (measurable_coreShort hC)
  have m2 : MeasurableSet {b | 3 ≤ countIn O b} :=
    measurableSet_le measurable_const (measurable_countIn hO)
  refine ⟨(m1.union m2).preimage (measurable_draw n), ?_⟩
  refine ((h n hn).1 _ (m1.union m2)).trans ?_
  have h2 : (poissonSample μ (n:ℝ≥0)).real {b | 3 ≤ countIn O b} ≤ (n * μ.real O) ^ 3 := by
    have h3 := poisson_three ((n:ℝ≥0) * (μ O).toNNReal)
    rw [← countIn_law μ _ hO, map_measureReal_apply (measurable_countIn hO)
      MeasurableSet.of_discrete] at h3
    simpa [measureReal_def, ENNReal.toReal] using h3
  have h4 := (measureReal_union_le (μ := poissonSample μ (n:ℝ≥0)) {b | t ≤ coreShort μ n J C w b}
    {b | 3 ≤ countIn O b}).trans (add_le_add (coreShort_tail μ hC hd hw hV hs ht) h2)
  gcongr

end OracleCount.RegularSecond.Upper
