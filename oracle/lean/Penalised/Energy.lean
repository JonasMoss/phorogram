module
public import Penalised.Template
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def energy (y : ℝ → ℝ) (e : Bin) := (y e.2 - y e.1)^2 / (e.2 - e.1)

theorem energy_split {a x b : ℝ} (y : ℝ → ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    energy y (a,b) ≤ energy y (a,x) + energy y (x,b) := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [energy]
  rcases hb.eq_or_lt with rfl|hb
  · simp [energy]
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have h₃ := sub_pos.mpr (ha.trans hb)
  simp only [energy]
  field_simp
  nlinarith only [sq_nonneg ((y x-y a)*(b-x)-(y b-y x)*(x-a))]

end OracleCount.Penalised.Local
