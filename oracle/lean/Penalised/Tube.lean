module
public import Penalised.Energy
import Mathlib.Tactic

/-! Uniform control of the fitted energy in a tube around the tent.
The bound counts length, so it is simultaneous for all real-cut tilings. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem tent_range (c t : ℝ) : 0 ≤ tent c t ∧ tent c t ≤ 3/2 := by
  unfold tent
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (abs_nonneg _)) (by norm_num)⟩

theorem energy_error {a b c δ : ℝ} {y : ℝ → ℝ} (hab : a+1 ≤ b)
    (hd : δ ≤ 1/2) (ha : |y a - tent c a| ≤ δ) (hb : |y b - tent c b| ≤ δ) :
    |energy y (a,b) - energy (tent c) (a,b)| ≤ 8*δ := by
  have he := (abs_nonneg _).trans ha
  have h₁ : |(y b - y a) - (tent c b - tent c a)| ≤ 2*δ := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  have h₂ : |(y b - y a) + (tent c b - tent c a)| ≤ 4 := by
    obtain ⟨h₃,h₄⟩ := tent_range c a
    obtain ⟨h₅,h₆⟩ := tent_range c b
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  simp only [energy, ← sub_div, abs_div, abs_of_pos (show 0 < b-a by linarith)]
  rw [div_le_iff₀ (by linarith : 0 < b-a),sq_sub_sq,abs_mul]
  exact (mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num)).trans (by nlinarith)

theorem Tiles.tube_error {a b c δ : ℝ} {y : ℝ → ℝ} {l : List Bin} (hl : Tiles a b l)
    (hd : δ ≤ 1/2) (h : ∀ t, a ≤ t → t ≤ b → |y t - tent c t| ≤ δ) :
    |total (energy y) l - total (energy (tent c)) l| ≤ 8*δ*(b-a) := by
  induction hl with
  | nil => simp [total]
  | @cons a b d l hab ht ih =>
    have h₁ := h a le_rfl (by linarith [ht.ordered])
    have h₂ := h b (by linarith) ht.ordered
    have h₃ := energy_error hab hd h₁ h₂
    have h₄ := ih (fun t hbt htd => h t (by linarith) htd)
    have h₅ : 0 ≤ δ := (abs_nonneg _).trans h₁
    change |energy y (a,b) + total (energy y) l -
      (energy (tent c) (a,b) + total (energy (tent c)) l)| ≤ _
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add h₃ h₄).trans (by nlinarith))

def trial (a b c : ℝ) : List Bin := [(a,c-3/2),(c-3/2,c),(c,c+3/2),(c+3/2,b)]

theorem trial_tiles {a b c : ℝ} (ha : a ≤ c-3) (hb : c+3 ≤ b) :
    Tiles a b (trial a b c) :=
  .cons (by linarith) (.cons (by linarith) (.cons (by linarith) (.cons (by linarith) (.nil _))))

theorem trial_energy {a b c : ℝ} (ha : a ≤ c-3) (hb : c+3 ≤ b) :
    total (energy (tent c)) (trial a b c) = 3 := by
  have he (t : ℝ) (h : 3/2 ≤ |t-c|) : tent c t = 0 := max_eq_right (by linarith)
  have h₁ := he a (by linarith [neg_le_abs (a-c)])
  have h₂ := he b (by linarith [le_abs_self (b-c)])
  have h₃ := he (c-3/2) (by linarith [neg_le_abs (c-3/2-c)])
  have h₄ := he (c+3/2) (by linarith [le_abs_self (c+3/2-c)])
  have h₅ : tent c c = 3/2 := by norm_num [tent]
  norm_num [total,energy,trial,h₁,h₂,h₃,h₄,h₅,show c-(c-3/2) = 3/2 by ring]

end OracleCount.Penalised.Local
