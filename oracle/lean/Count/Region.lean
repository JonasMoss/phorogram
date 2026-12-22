module

public import Count.Blocks
public import Count.LocalCrossing

/-! Local information from arbitrary measurable regions. The extra
coordinate records whether there are ties. It is almost surely constant
and makes every mesh observation measurable even on exceptional samples. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

abbrev RegionIndex := Option {S : Set ℝ // MeasurableSet S}

def regionRecord (A : Set ℝ) (w : Batch) : RegionIndex → ℕ
  | none => if Function.Injective w.2 then 0 else 1
  | some S => countIn (S.val ∩ A) w

@[instance_reducible] def regionField (A : Set ℝ) : MeasurableSpace Batch :=
  MeasurableSpace.comap (regionRecord A) inferInstance

variable {A B S : Set ℝ}

theorem region_le (hA : MeasurableSet A) :
    regionField A ≤ (inferInstance : MeasurableSpace Batch) := by
  apply measurable_iff_comap_le.mp
  apply Measurable.of_eval
  rintro (_|S)
  · exact Measurable.ite measurableSet_batch_injective measurable_const measurable_const
  · exact measurable_countIn (S.property.inter hA)

theorem region_simple (A : Set ℝ) :
    MeasurableSet[regionField A] {w : Batch | Function.Injective w.2} := by
  have h : Measurable[regionField A] (regionRecord A) := measurable_iff_comap_le.mpr le_rfl
  have hm := (measurable_pi_apply (none : RegionIndex)).comp h
  have heq : {w : Batch | Function.Injective w.2} =
      ((fun y : RegionIndex → ℕ => y none) ∘ regionRecord A) ⁻¹' {0} := by
    ext w
    simp [regionRecord]
  rw [heq]
  exact hm (measurableSet_singleton 0)

theorem region_count (_hA : MeasurableSet A) (hS : MeasurableSet S) (hs : S ⊆ A) :
    Measurable[regionField A] (countIn S) := by
  have h : Measurable[regionField A] (regionRecord A) := measurable_iff_comap_le.mpr le_rfl
  have hm := (measurable_pi_apply (some ⟨S,hS⟩ : RegionIndex)).comp h
  change Measurable[regionField A] (countIn (S ∩ A)) at hm
  rwa [inter_eq_self_of_subset_left hs] at hm

theorem region_mono (hA : MeasurableSet A) (hB : MeasurableSet B) (hs : A ⊆ B) :
    regionField A ≤ regionField B := by
  let _ : MeasurableSpace Batch := regionField B
  apply measurable_iff_comap_le.mp
  apply Measurable.of_eval
  rintro (_|S)
  · exact Measurable.ite (region_simple B) measurable_const measurable_const
  · exact region_count hB (S.property.inter hA) (inter_subset_right.trans hs)

theorem window_region (a : ℝ) {b : ℝ} (hb : 0 < b) :
    windowField a b ≤ regionField (Ioc a (a+b)) := by
  let _ : MeasurableSpace Batch := regionField (Ioc a (a+b))
  apply measurable_iff_comap_le.mp
  apply Measurable.of_eval
  rintro (_|⟨n,k⟩)
  · exact region_count measurableSet_Ioc measurableSet_Ioc Subset.rfl
  · change Measurable[regionField (Ioc a (a+b))] (cellData (windowJumps a b) n k)
    rw [funext (window_cellData_eq a hb k.isLt)]
    exact Measurable.ite (region_simple _) (region_count measurableSet_Ioc
      (show MeasurableSet (windowCell a b n k) from measurableSet_Ioc)
      (windowCell_subset a hb k.isLt)) measurable_const

theorem region_indep (r : ℝ≥0) {ι : Type*} {A : ι → Set ℝ}
    (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    iIndep (fun i => regionField (A i)) (poissonSample uniformTime r) := by
  let S (i : ι) : RegionIndex → Set ℝ
    | none => ∅
    | some s => s.val ∩ A i
  have hs (i : ι) : ∀ j, MeasurableSet (S i j) := by
    rintro (_|s)
    · exact MeasurableSet.empty
    · exact s.property.inter (hm i)
  have hsub (i : ι) : ∀ j, S i j ⊆ A i := by
    rintro (_|s)
    · exact empty_subset _
    · exact inter_subset_right
  have he (i : ι) : (fun w j => countIn (S i j) w) =ᵐ[poissonSample uniformTime r]
      regionRecord (A i) := by
    filter_upwards [poissonSample_injective (μ := uniformTime) r] with w hw
    funext j
    rcases j with _|s
    · simp [S,countIn,regionRecord,hw]
    · rfl
  exact (iIndepFun_congr he).mp (independent_regions uniformTime r hd hs hsub)

theorem region_prod (r : ℝ≥0) {ι : Type*} [Fintype ι] {A : ι → Set ℝ} {E : ι → Set Batch}
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (he : ∀ i, MeasurableSet[regionField (A i)] (E i)) :
    (poissonSample uniformTime r).real (⋂ i, E i) =
      ∏ i, (poissonSample uniformTime r).real (E i) := by
  simp only [measureReal_def, (region_indep r hm hd).meas_iInter he, ENNReal.toReal_prod]

theorem region_iInter {ι : Type*} [Countable ι] {A : ι → Set ℝ} {E : ι → Set Batch}
    (hm : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) (hs : ∀ i, A i ⊆ B)
    (he : ∀ i, MeasurableSet[regionField (A i)] (E i)) :
    MeasurableSet[regionField B] (⋂ i, E i) := by
  let _ : MeasurableSpace Batch := regionField B
  exact MeasurableSet.iInter fun i => region_mono (hm i) hB (hs i) _ (he i)

theorem region_pair (r : ℝ≥0) {E F : Set Batch} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hd : Disjoint A B)
    (he : MeasurableSet[regionField A] E) (hf : MeasurableSet[regionField B] F) :
    (poissonSample uniformTime r).real (E ∩ F) =
      (poissonSample uniformTime r).real E * (poissonSample uniformTime r).real F := by
  let R : Bool → Set ℝ := fun i => if i then A else B
  let Z : Bool → Set Batch := fun i => if i then E else F
  have hm (i : Bool) : MeasurableSet (R i) := by
    cases i
    · exact hB
    · exact hA
  have hd' : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd.symm
    · exact hd
    · exact (hij rfl).elim
  have hz (i : Bool) : MeasurableSet[regionField (R i)] (Z i) := by
    cases i
    · exact hf
    · exact he
  have h := region_prod r hm hd' hz
  have eq : (⋂ i, Z i) = E ∩ F := by
    ext w
    simp [Z, and_comm]
  rw [eq, Fintype.prod_bool] at h
  exact h

end OracleCount
