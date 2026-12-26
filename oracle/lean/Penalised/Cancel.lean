module
public import Penalised.Cut
public import Penalised.Increment
public import Penalised.Window
import Mathlib.Tactic

/-! The second difference of expected surrogate slopes only charges paths
without a common cut. The exceptional set need not be measurable if a
measurable majorant is supplied. -/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def Good (θ p : ℝ) (n : ℕ) (W : Path) : Prop :=
  ∃ t : ℝ, ∀ q : ℝ, |q| ≤ 1/4 →
    AttainsCut W (θ/(1-q)) (p/(1-q)) 0 (n+2) t ∧
    AttainsCut W (θ/(1-q)) (p/(1-q)) 0 (n+1) t ∧
    AttainsCut (shift 1 W) (θ/(1-q)) (p/(1-q)) 0 (n+1) (t-1) ∧
    AttainsCut (shift 1 W) (θ/(1-q)) (p/(1-q)) 0 n (t-1)

def fourCap (θ p : ℝ) (n : ℕ) (W : Path) :=
  (cap θ p (n+2) W + cap θ p (n+1) W) +
  (cap θ p (n+1) (shift 1 W) + cap θ p n (shift 1 W))

def mixed (F : ℕ → Path → ℝ) (n : ℕ) (W : Path) :=
  (F (n+2) W - F (n+1) W) - (F (n+1) (shift 1 W) - F n (shift 1 W))

theorem Good.cancel_S {θ p q : ℝ} {n : ℕ} {W : Path}
    (h : Good θ p n W) (hq : |q| ≤ 1/4) :
    mixed (fun i => S θ p i q) n W = 0 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht q hq
  unfold mixed S
  linear_combination (1-q) * common_cut_cancel W _ _ _ n h₁ h₂ h₃ h₄

theorem Good.cancel_D {θ p q : ℝ} {n : ℕ} {W : Path}
    (h : Good θ p n W) (hq : |q| ≤ 1/4) :
    mixed (D θ p q) n W = 0 := by
  have hq' := h.cancel_S hq
  have hz := h.cancel_S (show |(0:ℝ)| ≤ 1/4 by norm_num)
  unfold mixed at hq' hz ⊢
  unfold D
  simp only [← sub_div]
  rw [div_eq_zero_iff]
  exact Or.inl (by linarith)

theorem integral_mixed (F : ℕ → Path → ℝ) (hF : ∀ i, Integrable (F i) wiener)
    (n : ℕ) : (∫ W, mixed F n W ∂wiener) = second (fun i => ∫ W, F i W ∂wiener) n := by
  have hs (i) : Integrable (fun W => F i (shift 1 W)) wiener :=
    (stationary_shift 1).integrable_comp_of_integrable (hF i)
  unfold mixed second
  have hu : Integrable (fun W => F (n+2) W - F (n+1) W) wiener := (hF _).sub (hF _)
  have hv : Integrable (fun W => F (n+1) (shift 1 W) - F n (shift 1 W)) wiener :=
    (hs _).sub (hs _)
  rw [integral_sub hu hv,
    integral_sub (hF _) (hF _), integral_sub (hs _) (hs _),
    integral_shift 1 (hF _), integral_shift 1 (hF _)]

theorem second_bound (θ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/4) (n : ℕ)
    {B : ℕ → Path → ℝ} (hi : Integrable (B n) wiener)
    (hB : ∀ᵐ W ∂wiener, 0 ≤ B n W ∧ (¬ Good θ p n W → fourCap θ p n W ≤ B n W)) :
    ‖second (fun i => ∫ W, D θ p q i W ∂wiener) n‖ ≤ ∫ W, B n W ∂wiener := by
  rw [← integral_mixed (D θ p q) (D_int θ hp hq)]
  apply norm_integral_le_of_norm_le hi
  filter_upwards [hB] with W hW
  by_cases h : Good θ p n W
  · rw [h.cancel_D hq, norm_zero]
    exact hW.1
  apply le_trans _ (hW.2 h)
  unfold mixed fourCap
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (D_bound θ p hq _ _) (D_bound θ p hq _ _)))
    ((norm_sub_le _ _).trans (add_le_add (D_bound θ p hq _ _) (D_bound θ p hq _ _))))

end OracleCount.Penalised.Local
