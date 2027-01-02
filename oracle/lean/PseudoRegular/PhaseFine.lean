module

public import PseudoRegular.PhaseBoxes
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- Uniform cover at a variable resolution, for use at each chaining step. -/
theorem phase_fine {L h B δ : ℝ} (hl : 1 ≤ L) (hh : 0 < h) (hh1 : h ≤ 1)
    (hb : 1 ≤ B) (hd : 0 < δ) (m j : ℕ) :
    ∃ (N : ℕ) (f : ScanRun m j → Fin N), (N:ℝ) ≤ 100*B*L/h^4 ∧
      ∀ r s, r.len δ ≤ 2*L → s.len δ ≤ 2*L → r.freq δ ≤ B → s.freq δ ≤ B →
      f r = f s → |r.leftLen δ-s.leftLen δ| ≤ h*L ∧ |r.len δ-s.len δ| ≤ h*L ∧
        |r.phase-s.phase| ≤ h ∧ |r.freq δ-s.freq δ| ≤ h/L := by
  have hL := zero_lt_one.trans_le hl
  have hB := zero_lt_one.trans_le hb
  obtain ⟨N,f,hN,hf⟩ := phase_encode (D := B*L/h) hd hL hh 0 m j
  refine ⟨N,f,?_,?_⟩
  · rw [hN]
    push_cast
    have h1 : (⌊2/h⌋₊:ℝ)+1 ≤ 3/h := by
      apply le_trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)
      field_simp
      linarith
    have h2 : (⌊B*L/h⌋₊:ℝ)+1 ≤ 2*B*L/h := by
      apply le_trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)
      field_simp
      nlinarith
    calc
      _ ≤ 3/h * (3/h * (3/h * (2*B*L/h))) := by gcongr
      _ ≤ _ := by field_simp; norm_num
  intro r s hr hs hr' hs' eq
  have hu (u : ScanRun m j) (hu : u.freq δ ≤ B) :
      0 ≤ u.freq δ-0 ∧ u.freq δ-0 ≤ B*L/h*(h/L) := by
    rw [sub_zero,show B*L/h*(h/L) = B by field_simp]
    exact ⟨by unfold ScanRun.freq; positivity,hu⟩
  exact hf r s hr hs (hu r hr') (hu s hs') eq

end OracleCount.PseudoRegular
