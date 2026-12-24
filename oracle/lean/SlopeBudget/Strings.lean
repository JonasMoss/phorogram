module

public import SlopeBudget.Rule
public import StringSlope.Mix
import Mathlib.Tactic

/-! # The slopes of the simulations under a bin budget

The slope of the taut string, the cosine slope with the number of terms by cross-validation, and
anything between the two, such as their mean, are consistent. So `budget_prob`, `budget_limit` and
`budget_guarded` hold for them. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeBudget
open GeneralPilot SharpRisk OracleCount.Budget FrequencyRule SlopeRule StringSlope
variable {f : ℝ → ℝ} {l a : ℝ} {b : ℕ → ℕ}

/-- s is the slope of the taut string with r = 1/2, z = 1 and k = n^{1/6}, rounded. -/
def IsString (f : ℝ → ℝ) (s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, IsStringSlope X (1/2/√n) (sixth n) 1 (s n X)

/-- m is the number of terms of the cosine series chosen by cross-validation. -/
def IsLevel (f : ℝ → ℝ) (m : ∀ n : ℕ, (Fin n → ℝ) → ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ ⌊cbrt n⌋₊ ∧
    ∀ j, 1 ≤ j → j ≤ ⌊cbrt n⌋₊ → levelCrit (m n X) X ≤ levelCrit j X

theorem string_consistent (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : IsString f s) : Consistent f s := by
  refine ⟨?_, fun η hη => string_slope_consistent h zero_le_one (by norm_num) window_ok.1
    window_ok.2 hs hη⟩
  filter_upwards [hs] with n hn
  filter_upwards [hn] with X hX
  obtain ⟨S, m, t, w, -, e⟩ := hX
  rw [e]; exact stringSlope_memLp X _ _ m t w

theorem cosine_consistent (h : H1Density f) {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hm : IsLevel f m) :
    Consistent f fun n X => cosSlope (m n X) X :=
  ⟨.of_forall fun _ => ae_of_all _ fun _ => sinePoly_memLp _ _, fun _ hη =>
    level_consistent h hm hη⟩

/-- The mean of the two slopes is consistent. -/
theorem mean_consistent (h : H1Density f) {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hu : IsString f u) (hm : IsLevel f m) :
    Consistent f fun n X x => (u n X x + cosSlope (m n X) X x) / 2 := by
  have h1 := string_consistent h hu
  have h2 := cosine_consistent h hm
  refine ⟨?_, fun η hη => between_consistent h h1.1 h2.1 (.of_forall fun n => ae_of_all _
    fun X x => ?_) h1.2 h2.2 hη⟩
  · filter_upwards [h1.1, h2.1] with n k1 k2
    filter_upwards [k1, k2] with X j1 j2
    refine (memLp_congr_ae (ae_of_all _ fun x => ?_)).mp ((j1.add j2).const_mul (1/2:ℝ))
    simp only [Pi.add_apply]; ring
  · rw [mem_uIcc]
    rcases le_total (u n X x) (cosSlope (m n X) X x) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- **The string slope attains the budget oracle**, without a guard, on the grid of the program. -/
theorem string_budget (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : IsString f s) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ gridExp n) X (s n X) 0 (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - budgetLoss f X (cap l n))}) atTop (𝓝 0) :=
  budget_prob h hl ha gridExp_ok (string_consistent h hs) (τ := fun _ => 0) (by simp) hB hη

/-- **The mean of the string slope and the cosine slope attains the budget oracle**, without a
guard, on the grid of the program. -/
theorem mean_budget (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a)
    {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hu : IsString f u)
    (hm : IsLevel f m) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, BudgetFit a l (fun n => 2 ^ gridExp n) X
      (fun x => (u n X x + cosSlope (m n X) X x) / 2) 0 (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - budgetLoss f X (cap l n))}) atTop (𝓝 0) :=
  budget_prob h hl ha gridExp_ok (mean_consistent h hu hm) (τ := fun _ => 0) (by simp) hB hη

/-- **In mean, with the guard**, for the string slope and for the mean of the two slopes. -/
theorem string_budget_mean (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a) {κ : ℝ} (hκ : 0 < κ)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : IsString f s) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ gridExp n) X (guardBy κ X (s n X)) 0 (B n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - budgetLoss f X (cap l n)) ∂sampleLaw f n) atTop (𝓝 0) :=
  (budget_guarded h hl ha hκ gridExp_ok (string_consistent h hs) (τ := fun _ => 0) (by simp)
    hm hB).2

theorem mean_budget_mean (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a) {κ : ℝ} (hκ : 0 < κ)
    {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hu : IsString f u)
    (hv : IsLevel f m) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, BudgetFit a l (fun n => 2 ^ gridExp n) X
      (guardBy κ X fun x => (u n X x + cosSlope (m n X) X x) / 2) 0 (B n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - budgetLoss f X (cap l n)) ∂sampleLaw f n) atTop (𝓝 0) :=
  (budget_guarded h hl ha hκ gridExp_ok (mean_consistent h hu hv) (τ := fun _ => 0) (by simp)
    hm hB).2

end OracleCount.SlopeBudget
