module
public import Penalised.FastSlopeSumScanCount
public import Penalised.FastSlopeSumScanWitnessLong
import Mathlib.Tactic

/-! Expected short counts after averaging the two sharp scan inequalities. Endpoint contributions stay explicit. See oracle/notes/response-profile.md,
Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountSharp
open Real Set MeasureTheory Filter Topology ShapeReplace SlopeSumRunScale
  SlopeSumBounds SlopeSumFit SlopeSumSelector SlopeSumScanCountBase SlopeSumScanCountMean
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ} {Y : Fin n → ℝ} {D : Bins}
  {x h L p δ R T M α γ w K c q v τ r y z u t a b B : ℝ}
  {E : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}
  {I J : Set ℝ} {m : Bool} {e d : ℝ × ℝ}

variable [IsProbabilityMeasure μ] {A C ρ : ℝ}

theorem long_upper (hs : Site n k f α γ w h L p v x) (hF : Pick μ f α γ w h L K p v q x c F)
    (hρ : 0 < ρ) (hw : ∀ᵐ Y ∂μ.restrict E,
      ∀ e ∈ F Y, h/L^6 < e.2-e.1 → ρ ≤ (e.2-e.1)/h) :
    SlopeSumScanCountMean.rate μ E false h L univ F ≤ 1/ρ := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have hi := (count_int hs hF false MeasurableSet.univ).restrict (s := E)
  have hu : (∫ Y in E, ((chosen false h L univ (F Y)).card:ℝ) ∂μ) ≤ ∫ _ in E, L^4/ρ ∂μ := by
    refine integral_mono_ae hi (integrable_const _) ?_
    filter_upwards [hw,ae_restrict_of_ae hF.near] with Y hy hD
    exact SlopeSumScanWitnessLong.upper hD.feasible.1 hs.safe.small.1 hL hy hρ
  rw [setIntegral_const,smul_eq_mul] at hu
  unfold SlopeSumScanCountMean.rate
  apply (div_le_iff₀ (by positivity : 0 < L^4)).mpr
  refine (hu.trans (mul_le_of_le_one_left (by positivity) measureReal_le_one)).trans_eq ?_
  ring

theorem long_lower (hs : Site n k f α γ w h L p v x) (hF : Pick μ f α γ w h L K p v q x c F)
    (hsep : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hw : ∀ᵐ Y ∂μ.restrict E,
      ∀ e ∈ F Y, h/L^6 < e.2-e.1 → (e.2-e.1)/h ≤ ρ) :
    μ.real E * ((L^4 - (1+L^4/δ)/L^6)/ρ - 2*(1+M/δ))/L^4 ≤
      SlopeSumScanCountMean.rate μ E false h L (trim x h L M) F := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have hi := (count_int hs hF false (show MeasurableSet (trim x h L M) from
    measurableSet_Ioo)).restrict (s := E)
  unfold SlopeSumScanCountMean.rate
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ L^4)
  rw [← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrable_const _) hi ?_
  filter_upwards [hw,hsep,ae_restrict_of_ae hF.near] with Y hy sep hD
  exact SlopeSumScanWitnessLong.lower hD.feasible.1 sep hs.safe.small.1 hL hδ ht hM hy hρ

theorem short_upper (hs : Site n k f α γ w h L p v x) (hF : Pick μ f α γ w h L K p v q x c F)
    (hsep : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hδ : 0 < δ) (hM : 0 ≤ M) :
    SlopeSumScanCountMean.rate μ E true h L univ F ≤
      SlopeSumRunTrim.rate μ E x h L M F + 2*(1+M/δ)/L^4 := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have hi := (count_int hs hF true MeasurableSet.univ).restrict (s := E)
  have hj := (count_int hs hF true (show MeasurableSet (trim x h L M) from
    measurableSet_Ioo)).restrict (s := E)
  have htotal (D : Bins) : ((chosen true h L univ D).card:ℝ) = number h L D := by
    have hu : chosen true h L univ D = shorts D (h/L^6) := by
      ext
      simp [chosen,accept,shorts]
    rw [hu]; rfl
  have hu := integral_mono_ae (hi.sub hj)
    (integrable_const (μ := μ.restrict E) (2*(1+M/δ))) (by
      filter_upwards [hsep,ae_restrict_of_ae hF.near] with Y sep hD
      dsimp only [Pi.sub_apply]
      rw [htotal,trim_true]
      exact (SlopeSumRunTrim.discard hD.feasible.1 sep hs.safe.small.1 hδ ht hM).2)
  rw [integral_sub' hi hj,setIntegral_const,smul_eq_mul] at hu
  rw [← SlopeSumScanCount.marked_rate,← sub_le_iff_le_add']
  unfold SlopeSumScanCountMean.rate
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (hu.trans
    (mul_le_of_le_one_left (by positivity) measureReal_le_one)) (by positivity)

theorem upper (hs : Site n k f α γ w h L p v x)
    (hF : Pick μ f α γ w h L K p v q x c F)
    (hsep : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hτ : 0 < τ) (hτ' : τ ≤ δ) (hr : 0 ≤ r) (hR : R ≤ r)
    (hM : r+τ ≤ M) (hmargin : 0 < ScanMargin.margin L)
    (hρ : 0 < ρ) (hw : ∀ᵐ Y ∂μ.restrict E,
      ∀ e ∈ F Y, h/L^6 < e.2-e.1 → ρ ≤ (e.2-e.1)/h)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ y, x+r*h ≤ y → y+h*τ+r*h ≤ x+tileWidth h L →
      (μ.restrict E).real (EventMeas.marks F (h/L^6) y h (EventGrid.grid τ L)) ≤
        B*(μ.restrict E).real (EventMeas.cuts F (h/L^6) y h (Ioo 0 τ)) + C) :
    volume.real (EventGrid.grid τ L) * SlopeSumRunTrim.rate μ E x h L M F ≤
      B*τ*(1/ρ)+C := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have h₀ : R ≤ M := (hR.trans (le_add_of_nonneg_right hτ.le)).trans hM
  have H := SlopeSumScanCount.transfer (m := true) (m' := false)
    hs hF hsep ht hτ hτ' hr hM h₀ (EventApply.measurable _ _)
    (EventGrid.subset hτ.le hL hmargin) measurableSet_Ioo (Subset.refl _) zero_le_one hB hC
    (fun y hl hu => by rw [one_mul]; exact hb y hl hu)
  rw [one_mul,SlopeSumScanCount.marked_rate,volume_real_Ioo_of_le hτ.le,sub_zero] at H
  exact H.trans (add_le_add
    (mul_le_mul_of_nonneg_left (long_upper hs hF hρ hw) (by positivity)) le_rfl)

theorem lower (hs : Site n k f α γ w h L p v x)
    (hF : Pick μ f α γ w h L K p v q x c F)
    (hsep : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hτ : 0 < τ) (hτ' : τ ≤ δ) (hr : 0 ≤ r) (hR : R ≤ r)
    (hM : r+τ ≤ M) (hmargin : 0 < ScanMargin.margin L)
    (hρ : 0 < ρ) (hw : ∀ᵐ Y ∂μ.restrict E,
      ∀ e ∈ F Y, h/L^6 < e.2-e.1 → (e.2-e.1)/h ≤ ρ)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : ∀ y, x+r*h ≤ y → y+h*τ+r*h ≤ x+tileWidth h L →
      A*(μ.restrict E).real (EventMeas.cuts F (h/L^6) y h (EventGrid.grid τ L)) ≤
        (μ.restrict E).real (EventMeas.marks F (h/L^6) y h (Ioo 0 τ)) + C) :
    A*volume.real (EventGrid.grid τ L) *
      (μ.real E * ((L^4 - (1+L^4/δ)/L^6)/ρ - 2*(1+M/δ))/L^4) ≤
      τ*(SlopeSumRunTrim.rate μ E x h L M F + 2*(1+M/δ)/L^4) + C := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have h₀ : R ≤ M := (hR.trans (le_add_of_nonneg_right hτ.le)).trans hM
  have H := SlopeSumScanCount.transfer (m := false) (m' := true)
    hs hF hsep ht hτ hτ' hr hM h₀ (EventApply.measurable _ _)
    (EventGrid.subset hτ.le hL hmargin) measurableSet_Ioo (Subset.refl _) hA zero_le_one hC
    (fun y hl hu => by rw [one_mul]; exact hb y hl hu)
  rw [one_mul,volume_real_Ioo_of_le hτ.le,sub_zero] at H
  have hδ := hτ.trans_le hτ'
  have hM₀ := (add_nonneg hr hτ.le).trans hM
  exact (mul_le_mul_of_nonneg_left (long_lower hs hF hsep ht hδ hM₀ hρ hw)
    (mul_nonneg hA measureReal_nonneg)).trans (H.trans (add_le_add
      (mul_le_mul_of_nonneg_left (short_upper hs hF hsep ht hδ hM₀) hτ.le) le_rfl))

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountSharp
