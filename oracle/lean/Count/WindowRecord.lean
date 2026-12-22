module

public import Count.LocalCounts
public import Count.PoissonWindow

/-! All observable mesh counts in a rescaled window, including its total. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

abbrev WindowIndex := Option (Σ n : ℕ, Fin n)

def windowRecord (a b : ℝ) (w : Batch) : WindowIndex → ℕ
  | none => countIn (Ioc a (a+b)) w
  | some ⟨n,k⟩ => cellData (windowJumps a b) n k w

abbrev windowField (a b : ℝ) : MeasurableSpace Batch :=
  MeasurableSpace.comap (windowRecord a b) inferInstance

variable {a b ε : ℝ} {r : ℝ≥0}

theorem windowRecord_measurable
    (h : MeshLaws (poissonSample uniformTime r) ε (windowJumps a b)) :
    Measurable (windowRecord a b) := by
  apply Measurable.of_eval
  rintro (_|⟨n,k⟩)
  · exact measurable_countIn measurableSet_Ioc
  · exact h.measurable n k k.isLt

theorem windowField_count (a b : ℝ) :
    Measurable[windowField a b] (countIn (Ioc a (a+b))) := by
  have h : Measurable[windowField a b] (windowRecord a b) := measurable_iff_comap_le.mpr le_rfl
  exact (measurable_pi_apply none).comp h

theorem windowField_cells (a b : ℝ) (n k : ℕ) (hk : k < n) :
    Measurable[windowField a b] (cellData (windowJumps a b) n k) := by
  have h : Measurable[windowField a b] (windowRecord a b) := measurable_iff_comap_le.mpr le_rfl
  exact (measurable_pi_apply (some ⟨n,⟨k,hk⟩⟩ : WindowIndex)).comp h

def recordSet (a b : ℝ) : WindowIndex → Set ℝ
  | none => Ioc a (a+b)
  | some ⟨n,k⟩ => windowCell a b n k

theorem recordSet_measurable (a b : ℝ) : ∀ i, MeasurableSet (recordSet a b i) := by
  rintro (_|⟨n,k⟩) <;> exact measurableSet_Ioc

theorem recordSet_subset (a : ℝ) (hb : 0 < b) : ∀ i, recordSet a b i ⊆ Ioc a (a+b) := by
  rintro (_|⟨n,k⟩)
  · exact Subset.rfl
  · exact windowCell_subset a hb k.isLt

theorem recordSet_ae (r : ℝ≥0) (a : ℝ) (hb : 0 < b) :
    (fun w i => countIn (recordSet a b i) w) =ᵐ[poissonSample uniformTime r] windowRecord a b := by
  filter_upwards [poissonSample_injective (μ := uniformTime) r] with w hw
  funext i
  rcases i with _|⟨n,k⟩
  · rfl
  · change countIn (windowCell a b n k) w = cellData (windowJumps a b) n k w
    rw [window_cellData_eq a hb k.isLt, ite_eq_left hw]

theorem windowRecord_indep (r : ℝ≥0) (a : ℝ) (hb : 0 < b) :
    IndepFun (windowRecord a b) (countIn (Ioc a (a+b))ᶜ) (poissonSample uniformTime r) :=
  (indep_complement uniformTime r measurableSet_Ioc (recordSet_measurable a b)
    (recordSet_subset a hb)).congr (recordSet_ae r a hb) (by rfl)

theorem outside_rate (n : ℕ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1) (hhalf : b ≤ 1/2) :
    (n:ℝ)/2 ≤ (((n:ℝ≥0) * (uniformTime (Ioc a (a+b))ᶜ).toNNReal : ℝ≥0) : ℝ) := by
  have hw : uniformTime.real (Ioc a (a+b)) = b := by
    rw [measureReal_def,uniformTime,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hab), Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hb.le]
  rw [NNReal.coe_mul,NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def,
    measureReal_compl measurableSet_Ioc,probReal_univ, hw]
  nlinarith [show (0:ℝ) ≤ n by positivity]

end OracleCount
