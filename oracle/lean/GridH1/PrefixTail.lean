module

public import GridH1.MarkedLeaves

/-! Geometric occupation tails via a finite partition and independent suffixes. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def firstOver (Z : ℕ → ℕ → Ω → ℝ) (B : ℝ) (i j : ℕ) : Set Ω :=
  {ω | B < Z i j ω ∧ ∀ l, i ≤ l → l < j → Z i l ω ≤ B}

theorem prefix_geometric {Z : ℕ → ℕ → Ω → ℝ} {B d : ℝ} {N : ℕ}
    (hb : 0 ≤ B) (hd : 0 ≤ d)
    (zero : ∀ i ≤ N, ∀ ω, Z i i ω = 0)
    (step : ∀ i j, i ≤ j → j < N → ∀ ω, Z i (j+1) ω ≤ Z i j ω + d)
    (mono : ∀ i j, i ≤ j → j ≤ N → ∀ ω, Z i j ω ≤ Z i N ω)
    (sub : ∀ i j, i ≤ j → j ≤ N → ∀ ω, Z i N ω ≤ Z i j ω + Z j N ω)
    (meas : ∀ i j, i ≤ j → j ≤ N → MeasurableSet (firstOver Z B i j))
    (ind : ∀ i j, i ≤ j → j ≤ N → ∀ v : ℝ, IndepSet (firstOver Z B i j) {ω | v < Z j N ω} P)
    (half : ∀ i ≤ N, P.real {ω | B < Z i N ω} ≤ 1/2) (k : ℕ) :
    ∀ i ≤ N, P.real {ω | k*(B+d) < Z i N ω} ≤ (1/2:ℝ)^k := by
  induction k with
  | zero =>
    intro i _
    rw [pow_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  | succ k ih =>
    intro i hi
    let I := Finset.Icc i N
    let F := firstOver Z B i
    let T (j : ℕ) := {ω | k*(B+d) < Z j N ω}
    have dis : (I : Set ℕ).PairwiseDisjoint F := by
      intro j hj l hl ne
      have ij := (Finset.mem_Icc.mp hj).1
      have il := (Finset.mem_Icc.mp hl).1
      apply Set.disjoint_left.mpr
      intro ω h1 h2
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact h1.1.not_ge (h2.2 j ij lt)
      exact h2.1.not_ge (h1.2 l il gt)
    have mass : ∑ j ∈ I, P.real (F j) ≤ 1/2 := by
      rw [← measureReal_biUnion_finset dis (fun j hj =>
        meas _ _ (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)]
      refine (measureReal_mono ?_).trans (half i hi)
      intro ω h
      obtain ⟨j,hj,hω⟩ := mem_iUnion₂.mp h
      exact hω.1.trans_le (mono i j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 ω)
    have cover : {ω | ((k+1:ℕ):ℝ)*(B+d) < Z i N ω} ⊆ ⋃ j ∈ I, F j ∩ T j := by
      intro ω h
      simp only [mem_ofPred_eq,Nat.cast_succ] at h
      have over : B < Z i N ω := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (add_nonneg hb hd)]
      let J := I.filter fun j => B < Z i j ω
      have ex : J.Nonempty := ⟨N,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,le_rfl⟩,over⟩⟩
      obtain ⟨j,hj,min⟩ := Finset.exists_min_image J id ex
      obtain ⟨mem,big⟩ := Finset.mem_filter.mp hj
      obtain ⟨ij,jn⟩ := Finset.mem_Icc.mp mem
      have prev (l) (il : i ≤ l) (lj : l < j) : Z i l ω ≤ B := by
        by_contra! gt
        exact lj.not_ge (min l (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨il,lj.le.trans jn⟩,gt⟩))
      have lt : i < j := ij.lt_of_ne (by rintro rfl; rw [zero _ hi] at big; linarith)
      have cap := step i (j-1) (by omega) (by omega) ω
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at cap
      refine mem_iUnion₂.mpr ⟨j,mem,⟨big,prev⟩,?_⟩
      change k*(B+d) < Z j N ω
      linarith only [h,cap,prev (j-1) (by omega) (by omega),sub i j ij jn ω]
    refine (measureReal_mono (μ := P) cover (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le I (fun j => F j ∩ T j)).trans ?_)
    rw [pow_succ']
    calc
      _ ≤ ∑ j ∈ I, P.real (F j)*(1/2:ℝ)^k := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨ij,jn⟩ := Finset.mem_Icc.mp hj
        have e : IndepSet (F j) (T j) P := ind i j ij jn _
        rw [measureReal_def,e.measure_inter_eq_mul,ENNReal.toReal_mul]
        exact mul_le_mul_of_nonneg_left (ih j jn) ENNReal.toReal_nonneg
      _ ≤ _ := by rw [← Finset.sum_mul]; gcongr

end OracleCount.GridH1
