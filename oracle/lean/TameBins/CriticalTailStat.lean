module

public import TameBins.CriticalTailUnit
public import TameBins.CriticalTailUps
import Mathlib.Tactic

/-!
# Statistics of a sample from a flat density, with a small random part

`tail_stat` is `LineCount.flat_stat` with other parameters. For every `ε` there are constants such
that the hypotheses of `Few.count_le` hold with a random part of mean at most `ε k^(2/3)`, and a
deterministic part `K k^(2/3)`. The window of `tail_ups` has length `β`, and the comparison of
`tail_unit` has about `ϱ₁ k^(1/3)` places (Lemma 3 of contents-critical.md, Steps 1 and 2).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Tail
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
open OracleCount.LineCount

/-- **Statistics of a flat sample**, with random part of mean at most `ε k^(2/3)`. -/
theorem tail_stat {ε : ℝ} (hε : 0 < ε) : ∃ T₀ K B₀ : ℝ, 2 ≤ T₀ ∧ 0 ≤ K ∧ 1 ≤ B₀ ∧
    ∀ (φ γ : ℝ → ℝ), Dens φ γ → Flat φ → ∀ k : ℕ, ∃ Q : (Fin k → ℝ) → ℝ, (∀ Y, 0 ≤ Q Y) ∧
      Integrable Q (iidLaw (densLaw φ) k) ∧
      (∫ Y, Q Y ∂iidLaw (densLaw φ) k) ≤ ε*(k:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ Y ∂iidLaw (densLaw φ) k, T₀ ≤ cube k → ∃ W V δ : ℝ, 0 ≤ V ∧ 0 < δ ∧ δ ≤ 1/2 ∧
        V + 3*W + B₀*cube k*(6*W) ≤ Q Y + K*cube k^2 ∧
        (∀ a b, 0 ≤ a → b ≤ 1 → δ ≤ b-a →
          ∃ D, Patch (fun _ => True) a b D ∧ k*lossOf φ Y D ≤ W) ∧
        (∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ δ → k*sampleMass Y l r ≤ W) ∧
        ∀ P, FreePartition P → (occupied Y P:ℝ) ≤ V + B₀*cube k*(k*histLoss φ Y P) := by
  obtain ⟨C₁, hC₁, hunit⟩ := tail_unit
  obtain ⟨C₂, hC₂, hups⟩ := tail_ups
  -- the length of the window
  set β := 1 + (2*C₂/ε)^2 with hβd
  have hβ : 1 ≤ β := by linarith [sq_nonneg (2*C₂/ε)]
  have hsβ : 0 < √β := Real.sqrt_pos.mpr (by linarith)
  have hCβ : C₂/√β ≤ ε/2 := by
    have h1 : 2*C₂/ε ≤ √β := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hsβ]
    rw [div_le_iff₀ hε] at h1
    linarith
  set B₀ := C₂*√β
  have hB₀ : 1 ≤ B₀ := by
    have : 1 ≤ √β := Real.one_le_sqrt.mpr hβ
    nlinarith
  -- the number of places
  set ϱ₁ := min (1/2) (ε/(54*B₀*C₁))
  have hϱ₁0 : 0 < ϱ₁ := lt_min (by norm_num) (by positivity)
  have hϱ₁1 : ϱ₁ ≤ 1/2 := min_le_left _ _
  have hϱ₁2 : 54*B₀*C₁*ϱ₁ ≤ ε := by
    have h1 : ϱ₁ ≤ ε/(54*B₀*C₁) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set T₀ := max (2*β) (2/ϱ₁)
  have hT₀β : 2*β ≤ T₀ := le_max_left _ _
  have hT₀ϱ : 2/ϱ₁ ≤ T₀ := le_max_right _ _
  have hT₀2 : 2 ≤ T₀ := by linarith
  refine ⟨T₀, 72*B₀/ϱ₁^2, B₀, hT₀2, by positivity, hB₀, fun φ γ hD h k => ?_⟩
  by_cases hk : T₀ ≤ cube k
  swap
  · exact ⟨fun _ => 0, fun _ => le_rfl, integrable_zero _ _ _, by rw [integral_zero]; positivity,
      ae_of_all _ fun Y h1 => (hk h1).elim⟩
  set T := cube k
  have hT : 2 ≤ T := hT₀2.trans hk
  have hT0 : 0 < T := by linarith
  have hkT : (k:ℝ) = T^3 := (cube_pow k).symm
  have hϱT : 2 ≤ ϱ₁*T := by
    have h1 := hT₀ϱ.trans hk
    rw [div_le_iff₀ hϱ₁0] at h1
    linarith
  set m := ⌈ϱ₁*T⌉₊
  have hm1 : ϱ₁*T ≤ m := Nat.le_ceil _
  have hm2 : (m:ℝ) ≤ 2*(ϱ₁*T) := by have := Nat.ceil_lt_add_one (by positivity : 0 ≤ ϱ₁*T); linarith
  have hm0 : 0 < m := Nat.ceil_pos.mpr (by positivity)
  set R := (ϱ₁*T)^2
  have hR4 : 4 ≤ R := by nlinarith
  have hRT : R ≤ T^2 := by
    have : ϱ₁*T ≤ T := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have hsR : √R = ϱ₁*T := Real.sqrt_sq (by positivity)
  have hkR : (k:ℝ)/R = T/ϱ₁^2 := by
    rw [hkT, div_eq_div_iff (by positivity) (by positivity)]; ring
  have hmR : 1/(m:ℝ)^2 ≤ 1/R := by
    gcongr
    exact pow_le_pow_left₀ (by positivity) hm1 2
  obtain ⟨W, hW0, hWi, hWm, hWae⟩ := hunit φ γ hD h k hT m hm0 R (by linarith) hRT
  obtain ⟨V, hV0, hVi, hVm, hVae⟩ := hups φ γ hD h k T hT hkT β hβ (by linarith)
  refine ⟨fun Y => V Y + (3+6*B₀*T)*W Y, fun Y => by have := hV0 Y; have := hW0 Y; positivity,
    hVi.add (hWi.const_mul _), ?_, ?_⟩
  · rw [integral_add hVi (hWi.const_mul _), integral_const_mul, cube_sq k]
    have e1 : (∫ Y, V Y ∂iidLaw (densLaw φ) k) ≤ ε/2*T^2 := by
      refine hVm.trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hCβ (by positivity)
    have e2 : (3+6*B₀*T)*(∫ Y, W Y ∂iidLaw (densLaw φ) k) ≤ ε/2*T^2 := by
      have h1 : (∫ Y, W Y ∂iidLaw (densLaw φ) k) ≤ C₁*(3*(ϱ₁*T)) := by
        refine hWm.trans ?_
        rw [hsR]
        gcongr
        linarith
      have h2 : 3+6*B₀*T ≤ 9*B₀*T := by nlinarith
      calc _ ≤ (9*B₀*T)*(C₁*(3*(ϱ₁*T))) :=
            mul_le_mul h2 h1 (integral_nonneg hW0) (by positivity)
          _ = (54*B₀*C₁*ϱ₁)*T^2/2 := by ring
          _ ≤ ε*T^2/2 := by gcongr
          _ = _ := by ring
    linarith
  · filter_upwards [hWae, hVae] with Y ⟨w1, w2⟩ hY _
    have hD₀ : (k:ℝ)*(4/R + 1/m^2) ≤ 8*T/ϱ₁^2 := by
      have h1 : (k:ℝ)*(4/R + 1/m^2) ≤ 5*(k/R) := by
        have : (k:ℝ)*(1/m^2) ≤ k*(1/R) := by gcongr
        have e : (k:ℝ)*(4/R + 1/m^2) = 4*(k/R) + k*(1/m^2) := by ring
        have e' : (k:ℝ)*(1/R) = k/R := by ring
        linarith
      rw [hkR] at h1
      have : 0 ≤ T/ϱ₁^2 := by positivity
      have e : 8*T/ϱ₁^2 = 8*(T/ϱ₁^2) := by ring
      linarith
    have hD₁ : 3*(k:ℝ)/R ≤ 8*T/ϱ₁^2 := by
      have e : 3*(k:ℝ)/R = 3*(k/R) := by ring
      rw [e, hkR]
      have : 0 ≤ T/ϱ₁^2 := by positivity
      have e : 8*T/ϱ₁^2 = 8*(T/ϱ₁^2) := by ring
      linarith
    refine ⟨W Y + 8*T/ϱ₁^2, V Y, 1/R, hV0 Y, by positivity,
      by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith, ?_,
      fun a b ha hb hab => ?_, fun l r hl hlr hr hd => (w2 l r hl hlr hr hd).trans (by linarith),
      fun P hP => (hY P hP).trans_eq (by ring)⟩
    · have hW := hW0 Y
      have h1 : 0 ≤ 8*T/ϱ₁^2 := by positivity
      have h2 : (3+6*B₀*T)*(8*T/ϱ₁^2) ≤ 72*B₀/ϱ₁^2*T^2 := by
        have h3 : 3+6*B₀*T ≤ 9*B₀*T := by nlinarith
        calc _ ≤ (9*B₀*T)*(8*T/ϱ₁^2) := by gcongr
          _ = _ := by ring
      nlinarith
    · obtain ⟨D, d1, d2⟩ := w1 a b ha hb hab
      exact ⟨D, d1, d2.trans (by linarith)⟩

end TameBins.Profile.Tails.Tail
