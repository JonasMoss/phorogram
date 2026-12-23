module

public import PhiFinite.ClusterConst
public import PhiFinite.ClusterWall

/-! # Isolated flat clusters are rare

Stage 4 of `oracle/notes/phi-law-finite.md`: Lemma 9.

* `flat_clusters_site`: with a site cost.
* `flat_clusters_rare`: with forbidden points. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- **Lemma 9 with a site cost.** -/
theorem flat_clusters_site : ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d₀ σ δ₀ : ℝ, 0 < d₀ ∧ 0 < σ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (b : ℕ → ℝ), 0 < δ → δ ≤ δ₀ →
      Even M → 1 ≤ δ * M → Site b →
        ∫⁻ g, (flatCount δ ρ d₀ σ g (pts (finCost δ e b g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := by
  intro e ρ ε he he1 hρ hρ1 hε
  have hY : 0 < 4/√(ρ*ε) := by positivity
  have hη : 0 < ε*ρ/192 := by positivity
  obtain ⟨d, σ, δ₀, h1, h2, h3, h4, h5⟩ := block_rare (ω := (ε*ρ/192)^4/(2*Real.exp (36/ρ))) he he1
    hρ hρ1 hY (by positivity)
  refine ⟨d, σ, δ₀, h1, h2, h3, fun δ M b hδ hδ0 hM hl hb => ?_⟩
  obtain ⟨ν, n1, n2, n3, n4, n5⟩ := h5 δ M b hδ hδ0 hM hb
  have hν : (0:ℝ) < ν := Nat.cast_pos.2 n1
  refine (site_of_here (w := 4*ν) (η := ε*ρ/192) hδ (hδ0.trans h4) he he1 hρ hρ1 hY hM hl hb n1 n2
    (by push_cast; linarith) hη.le fun X hX => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have h6 := n5 X hX
    have h7 : Real.exp (36/ρ) * (2*((ε*ρ/192)^4/(2*Real.exp (36/ρ)))) = (ε*ρ/192)^4 := by
      have := Real.exp_pos (36/ρ)
      field_simp
    rw [h7] at h6
    exact (pow_le_pow_iff_left₀ measureReal_nonneg hη.le (by norm_num)).1 h6
  · have h8 : 8/(ρ*(4/√(ρ*ε))^2) = ε/2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp; norm_num
    have h9 : 2*(ε*ρ/192)/(δ*ν) ≤ ε/2 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ = ε/2*(ρ/48) := by ring
        _ ≤ _ := by gcongr
    have h10 : 0 ≤ δ*M := by linarith
    rw [h8]; gcongr; linarith

/-- **Lemma 9.** -/
theorem flat_clusters_rare : ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d₀ σ δ₀ : ℝ, 0 < d₀ ∧ 0 < σ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ →
      Even M → 1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (flatCount δ ρ d₀ σ g (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := rare_of_site flat_clusters_site

end OracleCount.PhiFinite
