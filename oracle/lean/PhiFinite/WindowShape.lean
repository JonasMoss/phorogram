module

public import PhiFinite.FirmMain

/-! # One window: the three claims together

`window_shape` of section 9.6 in `oracle/notes/phi-law-finite.md`, from its three parts. The first
two are hypotheses here. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite

theorem window_shape_of
    (hU : ∀ e ρ s U Y h : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y → 1 ≤ h →
      ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ w ≤ 1 ∧ ∀ N : ℕ, 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M → (c+1)*N ≤ M →
        (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g → LevelUnder δ e ρ s U Y h K w S (c*N) N M g)
    (hK : ∀ e ρ s U Y x : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y → 0 < x →
      x < 1 → ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ (h : ℝ) (N : ℕ), h₀ ≤ h → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M → (c+1)*N ≤ M →
        (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g → LevelKnot δ e ρ s U Y h x S (c*N) N M g) :
    ∀ e ρ s U Y x : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < s → s < U → 1 ≤ Y →
    0 < x → x < 1 → ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h → ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ w ≤ 1 ∧
    ∀ (γ σ' : ℝ) (N : ℕ), 0 < γ → 0 < σ' → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ δ₀ → Even M → (c+1)*N ≤ M →
      (∀ k ∈ S, Odd k) → Quiet δ Y (c*N) g →
        LevelUnder δ e ρ s U Y h K w S (c*N) N M g ∧ LevelKnot δ e ρ s U Y h x S (c*N) N M g ∧
          FirmChain δ e ρ s U Y h γ σ' S (c*N) N M g := by
  intro e ρ s U Y x he he1 hρ hρ1 hs hsU hY hx hx1
  obtain ⟨h₁, a1, H1⟩ := hK e ρ s U Y x he he1 hρ hρ1 hs hsU hY hx hx1
  obtain ⟨h₂, a2, H2⟩ := firm_chain e ρ s U Y he he1 hρ hs hY
  refine ⟨max h₁ h₂, a1.trans (le_max_left _ _), fun h hh => ?_⟩
  have b1 := (le_max_left _ _).trans hh
  have b2 := (le_max_right _ _).trans hh
  obtain ⟨K, w, k1, k2, k3, H3⟩ := hU e ρ s U Y h he he1 hρ hρ1 hs hsU hY (a1.trans b1)
  refine ⟨K, w, k1, k2, k3, fun γ σ' N hγ hσ' hN hN2 => ?_⟩
  obtain ⟨δ₁, d1, D1⟩ := H1 h N b1 hN hN2
  obtain ⟨δ₂, d2, D2⟩ := H2 h γ σ' N b2 hγ hσ' hN
  obtain ⟨δ₃, d3, D3⟩ := H3 N hN hN2
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min d1 (lt_min d2 d3), fun δ M c S g hδ hδ' hM hc hS hq => ?_⟩
  have e1 := hδ'.trans (min_le_left _ _)
  have e2 := (hδ'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have e3 := (hδ'.trans (min_le_right _ _)).trans (min_le_right _ _)
  exact ⟨D3 δ M c S g hδ e3 hM hc hS hq, D1 δ M c S g hδ e1 hM hc hS hq,
    D2 δ M (c*N) S g hδ e2 hM (hN2.mul_left c) (by rw [← Nat.succ_mul]; exact hc) hS hq⟩

end OracleCount.PhiFinite
