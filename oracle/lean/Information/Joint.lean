module

public import Information.KL
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! An event can depend on the sample and any measurable description of a partition. -/
namespace OracleCount.Information
open MeasureTheory InformationTheory
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def mutualInfo (ρ : Measure (X × Y)) := klDiv ρ (ρ.fst.prod ρ.snd)

theorem selection_event {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {A : Set (X × Y)} {t : ℝ} (hA : MeasurableSet A) (hkl : mutualInfo ρ ≠ ⊤)
    (hs : ∀ y, ρ.fst.real {x | (x,y) ∈ A} ≤ Real.exp (-t)) :
    ρ.real A * t ≤ (mutualInfo ρ).toReal + Real.log 2 := by
  apply HistogramInfo.event_transfer (Q := ρ.fst.prod ρ.snd) hA hkl
  rw [Measure.real_def]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mp
  rw [Measure.prod_apply_symm hA]
  calc
    _ ≤ ∫⁻ _ : Y, ENNReal.ofReal (Real.exp (-t)) ∂ρ.snd := by
      apply lintegral_mono
      intro y
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr (hs y)
    _ = _ := by simp

end
end OracleCount.Information
