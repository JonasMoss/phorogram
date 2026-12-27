module
public import Penalised.FastSlopeSumScanCountSharp
public import Penalised.FastEventCoeff
import Mathlib.Tactic

/-! Pair the tilted and untilted selectors at their common frozen offset. See oracle/notes/response-profile.md,
Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountSharp
open Real Set MeasureTheory Filter Topology ShapeReplace SlopeSumRunScale
  SlopeSumBounds SlopeSumFit SlopeSumSelector EventCoeff ScanBlocks EventMeas
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ} {Y : Fin n → ℝ} {D : Bins}
  {x h L p δ R T M α γ w K c q v τ r y z u t a b B : ℝ}
  {E : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}
  {I J : Set ℝ} {m : Bool} {e d : ℝ × ℝ}

variable [IsProbabilityMeasure μ] {ρ η q₁ q₂ C : ℝ} {G : (Fin n → ℝ) → Bins}

theorem pair (hs : Site n k f α γ w h L p v x) (hs₀ : Site n k f α γ w h L p 0 x)
    (hF : Pick μ f α γ w h L K p v q₁ x c F) (hG : Pick μ f α γ w h L K p 0 q₂ x c G)
    (hsepF : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (hsepG : ∀ᵐ Y ∂μ.restrict E, Separated f Y (G Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hτ : 0 < τ) (hτ' : τ ≤ δ) (hr : 0 ≤ r) (hR : R ≤ r)
    (hM : r+τ ≤ M) (hmargin : 0 < ScanMargin.margin L)
    (hη : 0 < η) (hρ : η < ρ) (hκ : η ≤ kappa ρ)
    (hwF : ∀ᵐ Y ∂μ.restrict E,
      ∀ e ∈ F Y, h/L^6 < e.2-e.1 → |(e.2-e.1)/h-ρ| < η)
    (hwG : ∀ᵐ Y ∂μ.restrict E,
      ∀ e ∈ G Y, h/L^6 < e.2-e.1 → |(e.2-e.1)/h-ρ| < η)
    (hC : 0 ≤ C)
    (hb : ∀ y, x+r*h ≤ y → y+h*τ+r*h ≤ x+tileWidth h L →
      let A := (kappa ρ-η)*rare z
      let B := (kappa ρ+η)*rare z
      let cut := h/L^6
      (μ.restrict E).real (marks F cut y h (EventGrid.grid τ L)) ≤
        B*(μ.restrict E).real (cuts F cut y h (Ioo 0 τ)) + (1+B)*(C/L^6) ∧
      A*(μ.restrict E).real (cuts G cut y h (EventGrid.grid τ L)) ≤
        (μ.restrict E).real (marks G cut y h (Ioo 0 τ)) + (1+A)*(C/L^6)) :
    volume.real (EventGrid.grid τ L) * SlopeSumRunTrim.rate μ E x h L M F ≤
      (kappa ρ+η)*rare z*τ*(1/(ρ-η))+(1+(kappa ρ+η)*rare z)*(C/L^6) ∧
    (kappa ρ-η)*rare z*volume.real (EventGrid.grid τ L) *
      (μ.real E * ((L^4 - (1+L^4/δ)/L^6)/(ρ+η) - 2*(1+M/δ))/L^4) ≤
      τ*(SlopeSumRunTrim.rate μ E x h L M G + 2*(1+M/δ)/L^4) +
        (1+(kappa ρ-η)*rare z)*(C/L^6) := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have hρ' := hη.trans hρ
  have hκ' := hη.trans_le hκ
  have hA := mul_nonneg (sub_nonneg.mpr hκ) (show 0 ≤ rare z from (exp_pos _).le)
  have hB : 0 ≤ (kappa ρ+η)*rare z := mul_nonneg (by positivity) (exp_pos _).le
  constructor
  · refine upper hs hF hsepF ht hτ hτ' hr hR hM hmargin (sub_pos.mpr hρ)
      ?_ hB (by positivity) (fun y hy hy' => (hb y hy hy').1)
    filter_upwards [hwF] with Y H e he he'
    linarith only [(abs_lt.mp (H e he he')).1]
  refine lower hs₀ hG hsepG ht hτ hτ' hr hR hM hmargin (add_pos hρ' hη)
    ?_ hA (by positivity) (fun y hy hy' => (hb y hy hy').2)
  filter_upwards [hwG] with Y H e he he'
  linarith only [(abs_lt.mp (H e he he')).2]

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountSharp
