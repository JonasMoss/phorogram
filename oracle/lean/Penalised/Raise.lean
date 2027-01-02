module
public import Penalised.Candidates
public import Penalised.Translate
import Mathlib.Tactic

/-! Add the triangular tent by three translations along Brownian covariance
directions. Only values on the finite block enter the probability estimate. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def moveProbe (r m : ℝ) (W : Path) := W + m • probe r

def raiseTent (t M : ℝ) :=
  moveProbe (t+3/2) (-M) ∘ moveProbe t (2*M) ∘ moveProbe (t-3/2) (-M)

theorem raise_eq (W : Path) (t M x : ℝ) (hx : 0 ≤ x) :
    raiseTent t M W x = W x + M * tent t x := by
  have he : tent t x = -min x (t-3/2) + 2*min x t - min x (t+3/2) := by
    unfold tent
    grind
  simp [raiseTent,moveProbe,probe,max_eq_left hx,he]
  ring

theorem move_meas {E : Set Path} (he : MeasurableSet E) (r m : ℝ) :
    MeasurableSet (moveProbe r m '' E) :=
  (MeasurableEquiv.addRight (m • probe r)).measurableSet_image.mpr he

theorem move_band {A B r m : ℝ} {E : Set Path} (he : E ⊆ band A)
    (hr : 4 ≤ r) (hr' : r ≤ 8) (hm : |m| ≤ B) :
    moveProbe r m '' E ⊆ band (A+8*B) := by
  rintro _ ⟨W,hw,rfl⟩ x hx
  have h : |probe r x| ≤ 8 := by
    simp only [probe,ContinuousMap.coe_mk,max_eq_left hx.1]
    rw [abs_of_nonneg (le_min hx.1 (by linarith : 0 ≤ r))]
    exact (min_le_right _ _).trans hr'
  change |W x + m * probe r x| ≤ _
  apply (abs_add_le _ _).trans
  apply add_le_add (he hw x hx)
  rw [abs_mul,mul_comm 8]
  exact mul_le_mul hm h (abs_nonneg _) ((abs_nonneg _).trans hm)

theorem tent_estimate {A M : ℝ} (ha : 0 ≤ A) (hm : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t-6| ≤ 1/4 → ∀ E : Set Path, MeasurableSet E →
      E ⊆ band A → c * wiener.real E ≤ wiener.real (raiseTent t M '' E) := by
  obtain ⟨c,hc,h⟩ := probe_shift (A+8*(2*M)+8*(2*M)) (2*M) (by positivity) (by positivity)
  refine ⟨c*(c*c),by positivity,?_⟩
  intro t ht E he he'
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have h₁ : 4 ≤ t-3/2 := by linarith
  have h₂ : t+3/2 ≤ 8 := by linarith
  have h₃ : |-M| ≤ 2*M := by rw [abs_neg,abs_of_pos hm]; linarith
  have h₄ : |2*M| ≤ 2*M := le_of_eq (abs_of_pos (by positivity))
  have i := move_band he' h₁ (by linarith) h₃
  have j := move_band i (by linarith : 4 ≤ t) (by linarith) h₄
  have e₁ := move_meas he (t-3/2) (-M)
  have e₂ := move_meas e₁ t (2*M)
  have g₁ := h _ _ h₁ (by linarith) h₃ _ he (by
    intro W hw
    linarith [he' hw (t-3/2) ⟨by linarith,by linarith⟩])
  have g₂ := h t _ (by linarith) (by linarith) h₄ _ e₁ (by
    intro W hw
    linarith [i hw t ⟨by linarith,by linarith⟩])
  have g₃ := h _ _ (by linarith) h₂ h₃ _ e₂ (fun _ hw => j hw _ ⟨by linarith,by linarith⟩)
  rw [raiseTent, image_comp, image_comp, mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left g₁ hc.le).trans g₂) hc.le).trans g₃

end OracleCount.Penalised.Local
