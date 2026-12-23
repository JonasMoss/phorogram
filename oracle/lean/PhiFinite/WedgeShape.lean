module

public import PhiFinite.WedgeUnder
public import PhiFinite.WindowShape

/-! # One window

`window_shape` of section 9.6 in `oracle/notes/phi-law-finite.md`: `level_under`, `level_knot` and
`firm_chain` with common constants. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite

/-- **One window.** s is the smallest and U the largest kink size that is used, x a small relative
error. h is chosen after Y, s, x, and N after h. -/
theorem window_shape : ∀ e ρ s U Y x : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y →
    0 < x → x < 1 → ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h → ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ w ≤ 1 ∧
    ∀ (γ σ' : ℝ) (N : ℕ), 0 < γ → 0 < σ' → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M → (c+1)*N ≤ M →
      (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g →
        LevelUnder δ e ρ s U Y h K w S (c*N) N M g ∧ LevelKnot δ e ρ s U Y h x S (c*N) N M g ∧
          FirmChain δ e ρ s U Y h γ σ' S (c*N) N M g :=
  window_shape_of level_under level_knot

end OracleCount.PhiFinite
