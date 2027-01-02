module

public import PseudoRegular.WindowShort
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


/-- Only long bands need a sharp estimate. -/
def LongScan : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop,
    ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ, j < m →
    ∃ W : (ℕ → ℝ) → ℝ, Integrable (fun g => W g ^ 4) gaussLaw ∧
      (∫ g, W g ^ 4 ∂gaussLaw) ≤ η*(L*log L)^2 ∧
      ∀ᵐ g ∂gaussLaw, ∀ r : ScanRun m j, L ≤ r.len δ → r.len δ ≤ 2*L →
        r.noise δ g - r.gap δ ≤ √(binRate*r.len δ*log (1+r.len δ)) + W g

theorem LongScan.scan (h : LongScan) : WindowScan := by
  intro η he
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h η he)
  let C := 256*(10^8*100*100000*(4*binRate)^2 + regularK^4*(max 1 A)^2)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,?_⟩
  intro δ hd m _
  refine ⟨windowB (scanWidth δ),windowB_int _ _,windowB_mean _ _,?_⟩
  intro j hj L hl
  by_cases ha : max 1 A ≤ L
  · obtain ⟨W,hi,hw,hae⟩ := hA L (le_trans (le_max_right _ _) ha) δ hd m j hj
    refine ⟨W,hi,hw.trans ?_,?_⟩
    · have hl' : 0 ≤ log L := log_nonneg (le_trans (le_max_left _ _) ha)
      have hle : log L ≤ log (1+L) := log_le_log hl (by linarith)
      calc
        _ = L^2*(η*(log L)^2) := by ring
        _ ≤ L^2*(η*(log (1+L))^2) := by gcongr
        _ ≤ _ := by gcongr; linarith
    filter_upwards [hae] with g hg
    intro r h1 h2
    rw [ScanRun.gain_eq]
    exact hg r h1 h2
  obtain ⟨W,hi,hw,hae⟩ := window_short m j hd hl
  refine ⟨W,hi,hw.trans ?_,ae_of_all _ fun g r _ h2 =>
    (hae g r h2).trans (le_add_of_nonneg_left (sqrt_nonneg _))⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (show 0 ≤ η*(log (1+L))^2 by positivity)) (sq_nonneg L))
  unfold C
  have hle := le_of_not_ge ha
  gcongr

theorem LongScan.largePrice (h : LongScan) : LargePrice := h.scan.largePrice

end OracleCount.PseudoRegular
