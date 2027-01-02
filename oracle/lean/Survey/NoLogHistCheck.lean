import Survey.NoLogHist
import Survey.FloorLog

/-! `Survey.no_log_hist` for concrete densities, and the axioms. Run with
`lake env lean oracle/lean/Survey/NoLogHistCheck.lean`. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Survey
open OracleCount
open OracleCount.SquareRisk (Facts.pole Facts.pole_dens Facts.pole_rough Facts.pole_eq)

/-- The density (4/5) x^(-1/5), which has no bound, is in the class with p = 7/10 and W = 350. -/
example {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : Facts.pole x = 4/5 * x^(-(1/5):ℝ) := Facts.pole_eq hx
theorem pole_in : DyadicClass (7/10) 350 Facts.pole := by
  have h := (roughLE_iff Facts.pole_dens.memLp.integrable_sq).mp Facts.pole_rough
  have : Nonempty {S // Disjoint01 S} := ⟨⟨∅, by simp, by simp⟩⟩
  exact SquareClass.dyadic ⟨.of_qdens Facts.pole_dens ⟨350, h⟩, ciSup_le fun S => h S.1 S.2⟩

/-- The rule has the rate n^(-2/3) there. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - Facts.pole x)^2)) ∂samples Facts.pole n ≤
      ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨B, h1, -, -, h⟩ := no_log_hist
  obtain ⟨C, hC, H⟩ := h (7/10) (by norm_num) 350
  exact ⟨B, h1, C, hC, fun n hn => H n hn _ pole_in⟩

/-- The heights are the numbers of observations over n times the lengths. -/
example {n : ℕ} (X : Sample n) (B : Bins) (x : ℝ) :
    hist X B x = ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => count X e / (n * (e.2 - e.1))) x := rfl

/-- One class on which the floor K log n loses (log n)^(2/3) and this rule loses nothing: the class of `floor_log`. -/
example {K : ℝ} (hK : 0 < K) {B' : ∀ n, Sample n → Bins} (hB' : ∀ n X, ∃ T, FullTree K X T ∧ B' n X = treeBins T) :
    (∀ᶠ n : ℕ in Filter.atTop, ∃ f, DyadicClass 1 ((4 + 8/K)^(1:ℝ)) f ∧ (∀ x, f x ≤ 2) ∧
      ENNReal.ofReal (1/4 * (Real.log n / n)^(2/3:ℝ)) ≤
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B' n X) x - f x)^2)) ∂samples f n) ∧
    ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, DyadicClass 1 ((4 + 8/K)^(1:ℝ)) f →
      ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
        ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨B, h1, -, -, h⟩ := no_log_hist
  exact ⟨floor_log hK one_pos hB', B, h1, h 1 (by norm_num) _⟩

#check @no_log_hist
#print axioms no_log_hist
#print axioms SlowRule.rate
#print axioms pole_in
end Survey
