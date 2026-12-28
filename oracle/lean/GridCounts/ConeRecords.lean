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
  simp only [eq,centeredCount,ez,e0]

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

/-- Extend the sorted record by repeating the last observation. Include
both endpoints so the recorded mass is exactly that of the interval. -/
private theorem sorted_record {a b : ℝ} {S : Set ℝ} (hs : S.Finite)
    (hab : a ≤ b) (h : S ⊆ Icc a b) :
    ∃ (L : ℕ) (g : ℕ → ℝ), Monotone g ∧ g 0 = a ∧ g L = b ∧
      ∀ z ∈ S, ∃ k ≤ L, g k = z := by
  classical
  let H := (hs.insert b).insert a
  let F := H.toFinset
  have hc : 0 < F.card := Finset.card_pos.mpr ⟨a,H.mem_toFinset.mpr (mem_insert _ _)⟩
  let e := F.orderEmbOfFin rfl
  let L := F.card-1
  let k (j : ℕ) : Fin F.card := ⟨min j L,by unfold L; omega⟩
  let g := fun j => e (k j)
  have hg : Monotone g := fun _ _ hij => e.monotone (show k _ ≤ k _ from min_le_min hij le_rfl)
  have hr : range e = insert a (insert b S) := by rw [F.range_orderEmbOfFin]; simp [F]
  have hg' (j) : g j ∈ Icc a b := by
    have hj : g j ∈ insert a (insert b S) := hr ▸ mem_range_self (k j)
    rcases hj with he|he|hz
    · exact he.symm ▸ left_mem_Icc.mpr hab
    · exact he.symm ▸ right_mem_Icc.mpr hab
    · exact h hz
  have hv (z) (hz : z ∈ insert a (insert b S)) : ∃ j ≤ L, g j = z := by
    obtain ⟨i,rfl⟩ : z ∈ range e := hr.symm ▸ hz
    have hi : i.val ≤ L := by unfold L; omega
    exact ⟨i.val,hi,congrArg e (show k i.val = i from Fin.ext (min_eq_left hi))⟩
  obtain ⟨i,_,hi⟩ := hv a (mem_insert _ _)
  obtain ⟨j,hj,he⟩ := hv b (mem_insert_of_mem _ (mem_insert _ _))
  exact ⟨L,g,hg,le_antisymm ((hg (Nat.zero_le i)).trans_eq hi) (hg' 0).1,
    le_antisymm (hg' L).2 (he.symm.trans_le (hg hj)),
    fun z hz => hv z (mem_insert_of_mem _ (mem_insert_of_mem _ hz))⟩

/-- All path values for the joint miss, including any overlapping distant
guard tests, are determined by one count record of mass at most one half. -/
theorem common_record {a b : ℝ}
    (hfin : ∀ i, (T i).grid.Finite)
    (hpath : ∀ i, (T i).path = relativeCounts P n (c i) (x i))
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : P.real (Ioc a b) ≤ 1/2)
    (h0 : ∀ i, x i 0 ∈ Icc a b)
    (hs : ∀ i, ∀ z ∈ (T i).grid, x i z ∈ Icc a b) :
    ∃ (L : ℕ) (grid : ℕ → ℝ), Monotone grid ∧ P.real (Ioc (grid 0) (grid L)) ≤ 1/2 ∧
      ∀ u v : Batch, (∀ k ≤ L, countIn (Ioc (grid 0) (grid k)) u =
        countIn (Ioc (grid 0) (grid k)) v) → ∀ j, EqOn ((T j).path u) ((T j).path v) (T j).grid := by
  have hsub : (⋃ i, x i '' insert 0 (T i).grid) ⊆ Icc a b := by
    intro z hz
    obtain ⟨i,s,h,rfl⟩ := mem_iUnion.mp hz
    rcases h with rfl|h
    · exact h0 i
    · exact hs i s h
  obtain ⟨L,grid,hg,hg0,hgL,hcover⟩ := sorted_record (finite_sites hfin x) hab hsub
  refine ⟨L,grid,hg,by rwa [hg0,hgL],?_⟩
  intro u v h i z hz
  have he (s) (hs' : s ∈ insert 0 (T i).grid) :
      countIn (Ioc a (x i s)) u = countIn (Ioc a (x i s)) v := by
    obtain ⟨k,hk,he⟩ := hcover (x i s) (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hs'⟩)
    simpa only [hg0,he] using h k hk
  rw [hpath]
  exact relative_eq ha (h0 i).1 (hs i z hz).1
    (he 0 (mem_insert _ _)) (he z (mem_insert_of_mem _ hz)) _

end OracleCount.GridCone.Trial
