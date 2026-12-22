module

public import Count.WindowRecord
public import Count.BlockChar

/-! Independent windows with all resolutions observed at once. -/

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount


private lemma phase_sum {ι : Type*} [Fintype ι] {A : ι → Set ℝ}
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    {f : ι → ℝ → ℝ} (hz : ∀ i x, x ∉ A i → f i x = 0) (x : ℝ) :
    phase (fun y => ∑ i, f i y) x = ∑ i, phase (f i) x := by
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i,hi⟩ := hx
    have hn (j : ι) (h : j ≠ i) : f j x = 0 :=
      hz j x (fun h' => Set.disjoint_left.mp (hd h) h' hi)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [phase,hn j hj])]
    simp only [phase]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => hn j hj)]
  · push Not at hx
    simp [phase,fun i => hz i x (hx i)]

private lemma block_char (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {ι : Type*} [Fintype ι] {A : ι → Set ℝ}
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    {f : ι → ℝ → ℝ} (hm : ∀ i, Measurable (f i)) (hz : ∀ i x, x ∉ A i → f i x = 0) :
    (∫ w : Batch, cexp (↑(∑ i, ∑ j, f i (w.2 j)) * I) ∂poissonSample μ r) =
    ∏ i, (∫ w : Batch, cexp (↑(∑ j, f i (w.2 j)) * I) ∂poissonSample μ r) := by
  have h (w : Batch) : (∑ i, ∑ j, f i (w.2 j)) = ∑ j, ∑ i, f i (w.2 j) := Finset.sum_comm
  simp_rw [h,fun i => poissonSample_char μ r (hm i)]
  have hs : Measurable (fun y => ∑ i, f i y) := Finset.measurable_sum _ (fun i _ => hm i)
  rw [poissonSample_char μ r hs]
  simp_rw [phase_sum hd hz]
  rw [integral_finsetSum _ (fun i _ => phase_integrable (hm i)), Finset.mul_sum, Complex.exp_sum]

/-- Mutual independence across disjoint regions. Overlap is unrestricted
among the cells observed inside each individual region. -/
theorem independent_regions (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {ι κ : Type*} {A : ι → Set ℝ} {S : ι → κ → Set ℝ}
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hm : ∀ i j, MeasurableSet (S i j)) (hs : ∀ i j, S i j ⊆ A i) :
    iIndepFun (fun i w j => countIn (S i j) w) (poissonSample μ r) := by
  apply iindep_counts_of_char (fun i j => measurable_countIn (hm i j))
  intro a s t
  let f := fun i : ↥a => countTest (fun j : ↥(s i) => S i j) (t i)
  have hm' (i : ↥a) : Measurable (f i) :=
    measurable_countTest (S := fun j : ↥(s i) => S i j) (fun j => hm i j) (t i)
  have hz (i : ↥a) (x : ℝ) (hx : x ∉ A i) : f i x = 0 :=
    Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h => hx (hs i j h)) _
  have he (i : ↥a) (w : Batch) :
      (∑ j : ↥(s i), (countIn (S i j) w:ℝ) * t i j) = ∑ k, f i (w.2 k) :=
    countTest_sum (fun j : ↥(s i) => S i j) (t i) w
  simp_rw [he]
  exact block_char μ r (fun _ _ h => hd (fun eq => h (Subtype.ext eq))) hm' hz

variable {ι : Type*} {a b : ι → ℝ}

theorem windowRecord_iIndep (r : ℝ≥0) (hb : ∀ i, 0 < b i)
    (hd : Pairwise (fun i j => Disjoint (Ioc (a i) (a i + b i)) (Ioc (a j) (a j + b j)))) :
    iIndepFun (fun i => windowRecord (a i) (b i)) (poissonSample uniformTime r) := by
  rw [← iIndepFun_congr (fun i => recordSet_ae r (a i) (hb i))]
  exact independent_regions uniformTime r hd
    (fun i => recordSet_measurable (a i) (b i)) (fun i => recordSet_subset (a i) (hb i))

theorem window_events_independent (r : ℝ≥0) (hb : ∀ i, 0 < b i)
    (hd : Pairwise (fun i j => Disjoint (Ioc (a i) (a i + b i)) (Ioc (a j) (a j + b j))))
    {G : ι → Set Batch} (hg : ∀ i, MeasurableSet[windowField (a i) (b i)] (G i)) :
    iIndepSet G (poissonSample uniformTime r) := by
  have hi : iIndep (fun i => windowField (a i) (b i)) (poissonSample uniformTime r) :=
    windowRecord_iIndep r hb hd
  apply (iIndepSet_iff _ _).mpr
  intro s F hF
  refine hi.meas_biInter fun i his => ?_
  have hle : MeasurableSpace.generateFrom {G i} ≤ windowField (a i) (b i) :=
    MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hg i)
  exact hle _ (hF i his)

end OracleCount
