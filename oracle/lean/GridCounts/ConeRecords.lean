module
public import GridCounts.ConeDensityTrial
public import GridCounts.ConeRegions
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! # Count records for disjoint histogram trials

For oracle/notes/ratio-one-general.md, §3, Lemma 1, rate. For the
truncated failures, count only within each disjoint half-open block.
To transfer the joint failure to the fixed sample, use a single sorted
record of all sites including the distant guards and the origins.
-/

open Set MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.Trial

variable {P : Measure ℝ} [IsProbabilityMeasure P] {n r : ℕ}
    {T : Fin r → Trial Batch} {c : Fin r → ℝ} {x : Fin r → ℝ → ℝ}

/-- The two prefix counts before a shared left endpoint cancel, even
when the site precedes the origin or equals a block endpoint. -/
private theorem relative_eq {y : ℝ → ℝ} {z l : ℝ} {u v : Batch} (hl : 0 ≤ l)
    (h0 : l ≤ y 0) (hz : l ≤ y z)
    (e0 : countIn (Ioc l (y 0)) u = countIn (Ioc l (y 0)) v)
    (ez : countIn (Ioc l (y z)) u = countIn (Ioc l (y z)) v) (c : ℝ) :
    relativeCounts P n c y u z = relativeCounts P n c y v z := by
  have eq (w : Batch) : relativeCounts P n c y w z =
      centeredCount P n c l (y z) w - centeredCount P n c l (y 0) w := by
    rw [← centeredCount_sub hl hz,← centeredCount_sub hl h0,sub_sub_sub_cancel_right]
    rfl
  rw [eq,eq,centeredCount,centeredCount,centeredCount,centeredCount,ez,e0]

private theorem finite_sites (hfin : ∀ i, (T i).grid.Finite) (x : Fin r → ℝ → ℝ) :
    (⋃ i, x i '' insert 0 (T i).grid).Finite :=
  finite_iUnion fun i => ((hfin i).insert 0).image _

/-- Trial windows may share endpoints. The local records use disjoint
half-open blocks and the grids need not have the same cardinality. -/
theorem independent_counts {l d : Fin r → ℝ}
    (hfin : ∀ i, (T i).grid.Finite)
    (hpath : ∀ i, (T i).path = relativeCounts P n (c i) (x i))
    (hw : ∀ i, (T i).Inside)
    (hd : Pairwise (fun i j => Disjoint (Ioc (l i) (d i)) (Ioc (l j) (d j))))
    (hl : ∀ i, 0 ≤ l i) (h0 : ∀ i, x i 0 ∈ Icc (l i) (d i))
    (hs : ∀ i, ∀ z ∈ (T i).grid ∩ (T i).window, x i z ∈ Icc (l i) (d i)) :
    iIndepSet (fun i => (T i).localFail) (poissonSample P n) := by
  classical
  let F := (finite_sites hfin x).toFinset
  let e := F.orderEmbOfFin rfl
  let V := fun i (j : Fin F.card) => Ioc (l i) (min (e j) (d i))
  refine poisson_independent P n (A := fun i => Ioc (l i) (d i)) (V := V) hw hd
    (fun _ _ => measurableSet_Ioc) (fun _ _ => Ioc_subset_Ioc_right (min_le_right _ _)) ?_
  intro i u v h z hz
  have he (s) (hs' : s ∈ insert 0 (T i).grid) (hle : x i s ≤ d i) :
      countIn (Ioc (l i) (x i s)) u = countIn (Ioc (l i) (x i s)) v := by
    obtain ⟨j,hj⟩ : x i s ∈ range e := by
      rw [F.range_orderEmbOfFin]
      exact (finite_sites hfin x).mem_toFinset.mpr
        (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hs'⟩)
    simpa only [V,hj,min_eq_left hle] using h j
  rw [hpath]
  exact relative_eq (hl i) (h0 i).1 (hs i z hz).1
    (he 0 (mem_insert _ _) (h0 i).2)
    (he z (mem_insert_of_mem _ hz.1) (hs i z hz).2) _

end OracleCount.GridCone.Trial
