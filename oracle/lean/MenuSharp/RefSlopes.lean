module

public import PhiFinite.MatchMain
public import PhiFinite.Slopes
import PhiFinite.MatchBound
import PhiFinite.ClusterConst
import Mathlib.Tactic

/-! # A nearly optimal partition has the slopes of the reference curve

`ref_slopes` applies `slopes_agree` to the curve of the coarse mesh. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst)

theorem best_le_part {d : ℝ} (W : ℕ → ℝ) {K : Finset ℕ} {m : ℕ} (hK : Part K m) :
    best (cst d W) 0 m ≤ tot (cst d W) K 0 m :=
  SharpCount.Mesh.best_le_tot (G := cst d W) hK.1 hK.2.1 (Nat.zero_le m)

theorem ref_slopes : ∀ e ϑ r₁ : ℝ, 0 < e → e ≤ 1 → 0 < ϑ → 0 < r₁ → r₁ ≤ 1 → ∃ x₁ δ₀ : ℝ,
    0 < x₁ ∧ 0 < δ₀ ∧ ∀ (k : ℕ) (d : ℝ), 0 < k → 0 < d → k*d ≤ δ₀ → ∃ L : ℝ, ∀ M H : ℕ, Even M →
      r₁/2 ≤ H*d → H*d ≤ r₁ → L ≤ k*d*M → ∀ K : (ℕ → ℝ) → Finset ℕ, (∀ f, Part (K f) (k*M)) →
      (∀ P, MeasurableSet {f | K f = P}) →
      Integrable (fun f => tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M)) gaussLaw →
      ∫ f, tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M) ∂gaussLaw ≤
        ∫ f, best (cst d (SharpCount.Mesh.path d f)) 0 (k*M) ∂gaussLaw + x₁*(k*d*M) →
      ∫ f, tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M) ∂gaussLaw ≤ (sharpC+2)*(k*d*M) ∧
      Integrable (fun f => cellDiff d (SharpCount.Mesh.path d f) (K f) (fine d e k ∅ M f) H
        (k*M/H)) gaussLaw ∧
      ∫ f, cellDiff d (SharpCount.Mesh.path d f) (K f) (fine d e k ∅ M f) H (k*M/H) ∂gaussLaw ≤
        ϑ*(k*d*M) := by
  intro e ϑ r₁ he he1 hϑ hr₁ hr1
  have hC := sharpC_nonneg
  obtain ⟨x, δ₁, L₁, hx, hδ₁, H1⟩ := slopes_agree ϑ r₁ (sharpC+2) hϑ hr₁ hr1 (by linarith)
  obtain ⟨δ₂, hδ₂, H2⟩ := chain_mean e (min x 1) he he1 (lt_min hx one_pos)
  refine ⟨min x 1, min δ₁ δ₂, lt_min hx one_pos, lt_min hδ₁ hδ₂, fun k d hk hd hkd => ?_⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < k*d := mul_pos hk0 hd
  have hdδ : d ≤ k*d := le_mul_of_one_le_left hd.le (by exact_mod_cast hk)
  obtain ⟨L₂, H2⟩ := H2 (k*d) hδ (hkd.trans (min_le_right _ _))
  refine ⟨max 1 (max L₁ L₂), fun M H hM hH1 hH2 hL K hKp hKm hKi hKx => ?_⟩
  have l0 := (le_max_left _ _).trans hL
  have l1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at l0; linarith
    · exact h0
  have ek : d*((k*M:ℕ):ℝ) = k*d*M := by push_cast; ring
  obtain ⟨i1, c1⟩ := fine_cost (S := ∅) hd he hk hM0
  have c2 := H2 M ∅ hM l2 fun k hk => absurd hk (notMem_empty k)
  have part := fun g => spread_part hk (chain_part (k*d) e ∅ hM0 (groupSum k g))
  have lo := best_mean_ge hd (k*M)
  rw [ek] at lo
  have hi := integral_mono (best_integrable hd (k*M)) i1 fun f => best_le_part _ (part f)
  have x1 : (sharpC + min x 1)*(k*d*M) ≤ (sharpC+1)*(k*d*M) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_right x 1]) (by linarith)
  have x2 : (sharpC + min x 1)*(k*d*M) ≤ sharpC*(k*d*M) + x*(k*d*M) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left x 1]) (by linarith)
  have x3 : min x 1*(k*d*M) ≤ 1*(k*d*M) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
  have x4 : min x 1*(k*d*M) ≤ x*(k*d*M) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  have a1 : ∫ f, tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M) ∂gaussLaw ≤
      (sharpC+2)*(k*d*M) := by linarith
  refine ⟨a1, ?_⟩
  have := H1 d (k*M) H K (fine d e k ∅ M) hd (hdδ.trans (hkd.trans (min_le_left _ _))) hH1 hH2
    (by rw [ek]; exact l1) hKp part hKm (fine_eq_measurable d e k ∅ M) hKi i1 (by rw [ek]; exact a1)
    (by rw [ek]; linarith) (by rw [ek]; linarith) (by rw [ek]; linarith)
  rw [ek] at this
  exact this

end OracleCount.MenuSharp
