module
public import Penalised.FastSlopeSumBudget
import Mathlib.Tactic

/-! A signed local score difference on one deterministic tile. Both witnesses are regular in their respective units. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumPatch
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}

def unitWidth (f : ℝ → ℝ) (α γ h L p v x : ℝ) :=
  h * PressureIntegral.radius f x * LossTilt.spacing L p v (ratio f α γ x)

def Regular (f : ℝ → ℝ) (α γ h L p v x : ℝ) (B : Bins) :=
  Piece x (x+tileWidth h L) B ∧
    ∀ e ∈ B, e.2-e.1 ∈ Icc (unitWidth f α γ h L p v x/2) (2*unitWidth f α γ h L p v x)

theorem aligned (hr : 0 < PressureIntegral.radius f x) :
    SlopeBlockSpan.Range x h (PressureIntegral.radius f x) 0 (span L (PressureIntegral.radius f x))
      (LossTilt.spacing L p v (ratio f α γ x)) B ↔ Regular f α γ h L p v x B := by
  rw [SlopeBlockSpan.Range,endpoint hr,show SlopeBlockModel.coord x h (PressureIntegral.radius f x) 0 = x
    by simp [SlopeBlockModel.coord]]
  rfl

def LocalBound (f : ℝ → ℝ) (α γ w h L p v x : ℝ) (Y : Fin n → ℝ) (z : ℝ) :=
  ∃ C, Feasible w x (x+tileWidth h L) C ∧ Regular f α γ h L p 0 x C ∧
    ∀ D, Regular f α γ h L p v x D →
      scoreAt α γ f h L p v Y D ≤ scoreAt α γ f h L p 0 Y C + z

def Estimate (μ : Measure Ω) (E : Set Ω) (X : Ω → Fin n → ℝ)
    (f : ℝ → ℝ) (α γ w h L p v x : ℝ) :=
  ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω ∈ E, 0 ≤ Z ω) ∧
    (∀ᵐ ω ∂μ, ω ∉ E → LocalBound f α γ w h L p v x (X ω) (Z ω)) ∧
    (∫ ω, Z ω ∂μ) + tileWidth h L * tiltDensity f α γ L p v x ≤ tileWidth h L * (fee/L^2)

theorem estimate (H : Bounds f α γ h L e) (hx : x ∈ Ioo e.1 e.2) (hp : p ∈ Icc (L/2) (2*L))
    (hR : SlopeBlockPair.Repair μ E X α γ p v (ext f x) x h (PressureIntegral.radius f x)
      L w 0 (span L (PressureIntegral.radius f x)) (1/L^4) (1/L^5) f 4) :
    Estimate μ E X f α γ w h L p v x := by
  obtain ⟨R,hi,he,hq,hm⟩ := hR
  obtain ⟨hr,h₁,h₂⟩ := H.scale _ hx
  obtain ⟨hu,hu'⟩ := H.height _ hx
  have hh := H.positive
  refine ⟨fun ω => h*R ω,hi.const_mul _,fun ω h => mul_nonneg hh.le (he ω h),?_,?_⟩
  · filter_upwards [hq] with ω hω hout
    obtain ⟨C,hC,hreg,hall⟩ := hω hout
    rw [endpoint hr,show SlopeBlockModel.coord x h (PressureIntegral.radius f x) 0 = x by
      simp [SlopeBlockModel.coord]] at hC
    refine ⟨C,hC,(aligned hr).mp hreg,fun D hD => ?_⟩
    simpa only [scoreAt,zero_mul,sub_zero] using hall D ((aligned hr).mpr hD)
  have hs := hm.trans (amount H.level hr h₁ h₂ hp (rpow_pos_of_pos hu α).le hu')
  rw [integral_const_mul,tiltDensity,tileWidth,ratio]
  unfold span at hs
  unfold poolCurve
  convert mul_le_mul_of_nonneg_left hs hh.le using 1 <;> ring

end OracleCount.Penalised.Extreme.Fast.SlopeSumPatch
