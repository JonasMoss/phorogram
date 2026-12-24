module

public import Information.Threshold
public import SharpRisk.Main

@[expose] public section

/-! The sharp unrestricted risk is a universal lower bound, including for
randomized selections whose joint law has the specified sample marginal. -/
open MeasureTheory Filter Set
namespace OracleCount.Information
open GeneralPilot SharpRisk

private theorem oracle_le_lossOf {n : ℕ} {f : ℝ → ℝ} (hf : H1Density f)
    (X : Fin n → ℝ) {B : Bins} (hB : FreePartition B) :
    oracleLoss f X ≤ lossOf f X B := by
  refine (oracleLoss_le f X hB).trans_eq ?_
  rw [← histLoss_ext f X B,hB.histLoss_cont X hf.dens.cont]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hlr,hr⟩ := hB.proper e he
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr.le]
  intro x hx
  dsimp only
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

/-- No information restriction is needed for the unrestricted oracle floor. -/
theorem free_lower {f : ℝ → ℝ} (hf : H1Density f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {Y : Type} [MeasurableSpace Y]
      (ρ : Measure ((Fin n → ℝ) × Y)) [IsProbabilityMeasure ρ] (bins : Y → Bins),
      ρ.fst = sampleLaw f n → (∀ y, FreePartition (bins y)) →
      Integrable (scaledLoss f bins) ρ →
      sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) - ε ≤
        ∫ z, scaledLoss f bins z ∂ρ := by
  filter_upwards [oracle_lower hf he] with n hn
  intro Y _ ρ _ bins hx hb hi
  have hm : MeasurePreserving Prod.fst ρ (sampleLaw f n) := ⟨measurable_fst,hx⟩
  have hp (z : (Fin n → ℝ) × Y) :
      widthScale n ^ 2 * oracleLoss f z.1 ≤ scaledLoss f bins z :=
    mul_le_mul_of_nonneg_left (oracle_le_lossOf hf z.1 (hb z.2)) (sq_nonneg _)
  have ho : Integrable (fun z => widthScale n ^ 2 * oracleLoss f z.1) ρ := by
    refine hi.mono' (((measurable_oracleLoss hf n).comp measurable_fst).const_mul
      (widthScale n ^ 2)).aestronglyMeasurable ?_
    filter_upwards with z
    change ‖widthScale n ^ 2 * oracleLoss f z.1‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (oracleLoss_nonneg _ _))]
    exact hp z
  refine hn.trans ((le_of_eq ?_).trans (integral_mono ho hi hp))
  rw [integral_const_mul,← hm.map_eq,integral_map measurable_fst.aemeasurable
    (measurable_oracleLoss hf n).aestronglyMeasurable]
  rw [widthScale,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

end OracleCount.Information
