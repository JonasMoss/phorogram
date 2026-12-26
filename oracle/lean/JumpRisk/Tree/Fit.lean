module

public import JumpRisk.Tree.Line
public import JumpRisk.Tree.Basic

/-! # Least squares lines on the pieces of a fixed tree

`fit_risk`: their mean squared error is at most that of any lines on the same pieces, plus 2M/m
for each piece. The length of the pieces does not matter. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {M : ℝ} {P : Measure ℝ} {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}

theorem pw_left (l r : Tree) (a w : ℝ) (hw : 0 ≤ w) :
    EqOn (fun x => (pw φ l a (w/2) x - f x) ^ 2) (fun x => (pw φ (.node l r) a w x - f x) ^ 2)
      (uIoc a (a + w/2)) := fun x hx => by
  rw [uIoc_of_le (by linarith)] at hx
  simp only [pw, ite_eq_left hx.2]

theorem pw_right (l r : Tree) (a w : ℝ) (hw : 0 ≤ w) :
    EqOn (fun x => (pw φ r (a + w/2) (w/2) x - f x) ^ 2)
      (fun x => (pw φ (.node l r) a w x - f x) ^ 2) (uIoc (a + w/2) (a + w/2 + w/2)) :=
  fun x hx => by
    rw [uIoc_of_le (by linarith)] at hx
    simp only [pw, ite_eq_right (not_le.mpr hx.1)]

theorem pw_integrable
    (h : ∀ a w, IntervalIntegrable (fun x => (φ a w x - f x) ^ 2) volume a (a+w)) :
    ∀ (T : Tree) (a w : ℝ), 0 ≤ w →
      IntervalIntegrable (fun x => (pw φ T a w x - f x) ^ 2) volume a (a+w)
  | .leaf, a, w, _ => h a w
  | .node l r, a, w, hw => by
      have h1 := (pw_integrable h l a (w/2) (by linarith)).congr (pw_left l r a w hw)
      have h2 := (pw_integrable h r (a + w/2) (w/2) (by linarith)).congr (pw_right l r a w hw)
      have := h1.trans h2
      rwa [show a + w/2 + w/2 = a + w by ring] at this

theorem pw_error (h : ∀ a w, IntervalIntegrable (fun x => (φ a w x - f x) ^ 2) volume a (a+w))
    (l r : Tree) (a w : ℝ) (hw : 0 ≤ w) :
    ∫ x in a..(a+w), (pw φ (.node l r) a w x - f x) ^ 2 =
      (∫ x in a..(a + w/2), (pw φ l a (w/2) x - f x) ^ 2) +
      ∫ x in (a + w/2)..(a + w/2 + w/2), (pw φ r (a + w/2) (w/2) x - f x) ^ 2 := by
  have h1 := (pw_integrable h l a (w/2) (by linarith)).congr (pw_left l r a w hw)
  have h2 := (pw_integrable h r (a + w/2) (w/2) (by linarith)).congr (pw_right l r a w hw)
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => pw_left l r a w hw hx),
    intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => pw_right l r a w hw hx),
    intervalIntegral.integral_add_adjacent_intervals h1 h2, show a + w/2 + w/2 = a + w by ring]

variable {ι : Type*} [Fintype ι]

theorem Box.line_integrable (h : Box M P f) (Y : ι → ℝ) (a w : ℝ) :
    IntervalIntegrable (fun x => (lineFit Y a w x - f x) ^ 2) volume a (a+w) := by
  have e : (fun x => (lineFit Y a w x - f x) ^ 2) = fun x =>
      lineFit Y a w x ^ 2 - 2 * (f x * lineFit Y a w x) + f x ^ 2 := by ext x; ring
  have hc : Continuous (lineFit Y a w) := by unfold lineFit; fun_prop
  rw [e]
  exact (((hc.pow 2).intervalIntegrable _ _).sub
    ((h.intervalIntegrable hc _ _).const_mul 2)).add (h.sq_integrable _ _)

variable [Nonempty ι]

/-- **The mean error of least squares lines on a tree.** -/
theorem fit_risk (h : Box M P f) : ∀ (T : Tree) {a w e : ℝ}, 0 ≤ a → 0 < w → a + w ≤ 1 →
    Good f T a w e →
    Integrable (fun Y : ι → ℝ => ∫ x in a..(a+w), (pw (lineFit Y) T a w x - f x) ^ 2)
      (Measure.pi fun _ => P) ∧
    ∫ Y : ι → ℝ, (∫ x in a..(a+w), (pw (lineFit Y) T a w x - f x) ^ 2)
      ∂Measure.pi (fun _ => P) ≤ e + 2 * M / Fintype.card ι * T.leaves
  | .leaf, a, w, e, ha, hw, h1, ⟨c, s, he⟩ => by
      simpa [pw, Tree.leaves] using line_risk (ι := ι) h ha hw h1 he
  | .node l r, a, w, e, ha, hw, hb, ⟨e₁, e₂, he, h1, h2⟩ => by
      obtain ⟨i1, j1⟩ := fit_risk h l ha (half_pos hw) (by linarith) h1
      obtain ⟨i2, j2⟩ := fit_risk h r (by linarith) (half_pos hw) (by linarith) h2
      simp only [pw_error (h.line_integrable _) l r a w hw.le]
      refine ⟨i1.add i2, ?_⟩
      rw [integral_add i1 i2, Tree.leaves, Nat.cast_add]
      linarith

end OracleCount.JumpRisk
