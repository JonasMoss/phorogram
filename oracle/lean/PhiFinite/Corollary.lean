module

public import PhiFinite.CorollaryMain
public import PhiFinite.TwinRare
public import PhiFinite.ShortMain
public import PhiFinite.EndRare
public import PhiFinite.KinkRun
public import PhiFinite.KinkSum

/-! # Corollary 10

The parts A, B, C and D of stage 5 in `oracle/notes/phi-law-finite.md` put together. -/

open MeasureTheory
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- **Clusters with at least two knots are rare.** Lemma 9 and Lemma 8(b) together. -/
theorem clusters_rare : ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (pairCount δ ρ d (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) :=
  clusters_rare_of twin_rare calm_rare twin_of_cluster
    (fun h1 h2 h3 _ h4 g _ _ _ _ => bin_ge_right h1 h2 h3 h4 g)

/-- **Corollary 10.** -/
theorem short_kinks_rare : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ ρ₀ δ₀ : ℝ, 0 < ρ₀ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (shortKink δ ρ₀ g (pts (finCost δ e (wall δ e S M g) g) M))
          ∂gaussLaw ≤ ENNReal.ofReal (ε * (δ * M)) :=
  short_kinks_rare_of twin_rare calm_rare twin_of_cluster twin_of_run_left twin_of_run_right
    (fun h1 h2 h3 _ h4 g _ _ _ _ => bin_ge_left h1 h2 h3 h4 g)
    (fun h1 h2 h3 _ h4 g _ _ _ _ => bin_ge_right h1 h2 h3 h4 g)
    (fun h1 h2 h3 h4 _ h5 => kink_steep h1 h2 h3 h4 h5)
    (fun h1 h2 h3 _ h4 => kink_short h1 h2 h3 h4)
    short_len_rare start_rare finish_rare

end OracleCount.PhiFinite
