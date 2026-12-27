module
public import Penalised.FastLocateProjection
import Mathlib.Tactic

/-! The cubic tangent with actual long-bin loss and raw endpoint weight. Only the total count enters the remainder. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateTangent
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks LocateProfile
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {γ b U T h L d : ℝ} {D S : Bins} {e : ℝ × ℝ}
variable {r : ℝ}

private theorem error {a c m z : ℝ} (hh : 0 < h) (hl : 1 ≤ L) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hz : 0 ≤ z) :
    a*(c*(h/L^6)*(m+z)) ≤ a*c/L*(h*m) + a*c*z*h := by
  have hp := zero_lt_one.trans_le hl
  have h₁ := div_le_div_of_nonneg_left hh.le hp (le_self_pow₀ hl (by decide : 6 ≠ 0))
  have h₂ := h₁.trans (div_le_self hh.le hl)
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a*c*m by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a*c*z by positivity)]

theorem pathwise (hf : H1Density f) (P : Conditions f D S b U) (hg : 0 ≤ γ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) {Z : Finset ℝ}
    (hZ : Bias.Pieces (ext f) (LocateProfile.slope f) γ r Z) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} {h L : ℝ} {E : Bins}, 2 ≤ n → 0 < h → 1 ≤ L →
      (n:ℝ)*h^3 = L → FreePartition E → ∀ X : Fin n → ℝ,
      3/2*r^2*LocateLong.target f γ S ≤
        h⁻¹^2 * powerLoss γ (mix γ n) (ext f) X (longs E (h/L^6)) +
        h * RawWeight.total false (h/L^6) (value (ext f) γ) E +
        A*h + B/L * (h*number E 0 1) := by
  obtain ⟨_,H⟩ := model hf P
  obtain ⟨C,hC,hrg⟩ := regular hf P hg
  obtain ⟨A,ha⟩ := LocateProjection.count H hg
  obtain ⟨B,hb,hb'⟩ := LocateProjection.loss H hg
  have ht : 0 < LocateProfile.root := by unfold LocateProfile.root; positivity
  have hv := H.pos.trans_le H.ordered
  let a := 3*LocateProfile.root^2/12
  refine ⟨A+2*U^γ*Z.card+a*C*Z.card,B+a*C,by unfold a; positivity,?_⟩
  intro n h L E hn hh hl hc he X
  have hp := zero_lt_one.trans_le hl
  have hu := Bias.tangent (hrg.approx hg hr hr' hZ) he (inv_pos.mpr hh)
    ht.le (u := h/L^6) (by positivity) hC (by positivity)
  rw [intervalIntegral.integral_const_mul,LocateProfile.identity hf P hg,
    LocateProfile.root_cube,div_inv_eq_mul,
    show 3*LocateProfile.root^2 * (r^2*(LocateProfile.root * LocateLong.target f γ S) -
      C*(h/L^6)*(E.card+(Z.card:ℝ))) =
      18*r^2*LocateLong.target f γ S-12*a*(C*(h/L^6)*(E.card+(Z.card:ℝ))) by
        unfold a
        linear_combination 3*r^2*LocateLong.target f γ S*LocateProfile.root_cube] at hu
  have h₁ := mul_le_mul_of_nonneg_left (ha he (h/L^6)) hh.le
  have h₂ := hb' hn hh hl hc he X
  have h₃ := error hh hl (show 0 ≤ a by unfold a; positivity) hC
    (Nat.cast_nonneg E.card) (Nat.cast_nonneg Z.card)
  rw [LocateCount.unit he]
  simp only [div_eq_mul_inv] at hu h₁ h₂ h₃ ⊢
  linarith only [hu,h₁,h₂,h₃]

end OracleCount.Penalised.Extreme.Fast.LocateTangent
