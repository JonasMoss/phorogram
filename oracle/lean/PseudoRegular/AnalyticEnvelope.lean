module

public import PseudoRegular.AnalyticNull
public import PseudoRegular.GlobalChain
import Mathlib.Tactic

open MeasureTheory Set Filter TopologicalSpace
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {α β : Type*}
  [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
  {S : Set β} {F : α × β → ℝ}

/-- A Borel family may have an uncountable parameter space. The projection
of each strict superlevel is analytic and hence measurable after completion. -/
theorem analytic_iSup_aemeasurable (hS : MeasurableSet S) (hn : S.Nonempty)
    (hF : Measurable F) (hb : ∀ x, BddAbove (range fun y : S => F (x,y.val)))
    (μ : Measure α) [SFinite μ] : AEMeasurable (fun x => ⨆ y : S, F (x,y.val)) μ := by
  have : Nonempty S := hn.to_subtype
  refine NullMeasurable.aemeasurable (nullMeasurable_of_Ioi fun c => ?_)
  let E := {p : α × β | p.2 ∈ S ∧ c < F p}
  have hm : MeasurableSet E := (measurable_snd hS).inter (hF measurableSet_Ioi)
  have he : (fun x => ⨆ y : S, F (x,y.val)) ⁻¹' Ioi c = Prod.fst '' E := by
    ext x
    rw [mem_preimage,mem_Ioi,lt_ciSup_iff (hb x)]
    constructor
    · rintro ⟨⟨y,hy⟩,h⟩
      exact ⟨(x,y),⟨hy,h⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hy,h⟩,rfl⟩
    exact ⟨⟨y,hy⟩,h⟩
  rw [he]
  exact analytic_nullMeasurable (hm.analyticSet.image_of_continuous continuous_fst) μ

theorem analytic_iInf_aemeasurable (hS : MeasurableSet S) (hn : S.Nonempty)
    (hF : Measurable F) (hb : ∀ x, BddBelow (range fun y : S => F (x,y.val)))
    (μ : Measure α) [SFinite μ] : AEMeasurable (fun x => ⨅ y : S, F (x,y.val)) μ := by
  have : Nonempty S := hn.to_subtype
  refine NullMeasurable.aemeasurable (nullMeasurable_of_Iio fun c => ?_)
  let E := {p : α × β | p.2 ∈ S ∧ F p < c}
  have hm : MeasurableSet E := (measurable_snd hS).inter (hF measurableSet_Iio)
  have he : (fun x => ⨅ y : S, F (x,y.val)) ⁻¹' Iio c = Prod.fst '' E := by
    ext x
    rw [mem_preimage,mem_Iio,ciInf_lt_iff (hb x)]
    constructor
    · rintro ⟨⟨y,hy⟩,h⟩
      exact ⟨(x,y),⟨hy,h⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hy,h⟩,rfl⟩
    exact ⟨⟨y,hy⟩,h⟩
  rw [he]
  exact analytic_nullMeasurable (hm.analyticSet.image_of_continuous continuous_fst) μ

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {η : ℝ} {f : Path → ℝ}

theorem smallShift_closed (η : ℝ) : IsClosed {v : Path | smallShift η v} := by
  simp only [smallShift,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun t => ?_) (isClosed_iInter fun s =>
    isClosed_iInter fun t => ?_) <;> exact isClosed_le (by fun_prop) continuous_const

theorem smallShift_zero (hη : 0 ≤ η) : smallShift η 0 := by
  constructor
  · simpa using hη
  intro s t
  simpa using mul_nonneg hη (abs_nonneg (s.val-t.val))

theorem smallShift_iSup_aemeasurable (hη : 0 ≤ η) (hf : Measurable f)
    (hb : BddAbove (range f)) (μ : Measure Path) [SFinite μ] :
    AEMeasurable (fun x => ⨆ y : {v : Path // smallShift η v}, f (x-y.val)) μ := by
  refine analytic_iSup_aemeasurable (S := {v : Path | smallShift η v})
    (F := fun p => f (p.1 - p.2)) (smallShift_closed η).measurableSet
    ⟨0,smallShift_zero hη⟩ (hf.comp (by fun_prop)) (fun x => hb.mono ?_) μ
  rintro _ ⟨v,rfl⟩
  exact mem_range_self _

theorem smallShift_iInf_aemeasurable (hη : 0 ≤ η) (hf : Measurable f)
    (hb : BddBelow (range f)) (μ : Measure Path) [SFinite μ] :
    AEMeasurable (fun x => ⨅ y : {v : Path // smallShift η v}, f (x-y.val)) μ := by
  refine analytic_iInf_aemeasurable (S := {v : Path | smallShift η v})
    (F := fun p => f (p.1 - p.2)) (smallShift_closed η).measurableSet
    ⟨0,smallShift_zero hη⟩ (hf.comp (by fun_prop)) (fun x => hb.mono ?_) μ
  rintro _ ⟨v,rfl⟩
  exact mem_range_self _

theorem normShift_iInf_aemeasurable (hη : 0 ≤ η) (hf : Measurable f)
    (hb : BddBelow (range f)) (μ : Measure Path) [SFinite μ] :
    AEMeasurable (fun x => ⨅ y : {v : Path // ‖v‖ ≤ η}, f (x-y.val)) μ := by
  refine analytic_iInf_aemeasurable (S := {v : Path | ‖v‖ ≤ η})
    (F := fun p => f (p.1 - p.2)) (isClosed_le continuous_norm continuous_const).measurableSet
    ⟨0,by simpa using hη⟩ (hf.comp (by fun_prop)) (fun x => hb.mono ?_) μ
  rintro _ ⟨v,rfl⟩
  exact mem_range_self _

end OracleCount.PseudoRegular
