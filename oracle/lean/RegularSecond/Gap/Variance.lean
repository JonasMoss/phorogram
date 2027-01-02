module

public import RegularSecond.Gap.Separate
public import RegularSecond.Formula.Interface

/-! # Variances and covariances of the losses near m₀ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Noise Formula

variable {f f' : ℝ → ℝ}

theorem quadJ_loss_mono (hf : UnitH1 f f') (m m' : ℕ) : 0 ≤ quadJ 0 lossWeights f m m' ∧
    quadJ 0 lossWeights f m m' ≤ quadJ 0 lossWeights f m m := by
  obtain ⟨F, hF, hb⟩ := flat hf
  rw [quadJ_loss, quadJ_loss]
  refine ⟨mul_nonneg m.cast_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    intervalIntegral.integral_nonneg zero_le_one fun y _ => ?_), ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (same_nonneg _ _ _) (same_nonneg _ _ _)) (hf.nonneg _))
      (hf.nonneg _)
  · exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
      (inner_integrable hb _ _) (inner_integrable hb _ _) fun x _ => inner_mono hb hf.nonneg _ _ _)
      m.cast_nonneg

/-- m is within δm₀ of m₀. -/
def Close (f' : ℝ → ℝ) (δ : ℝ) (n m : ℕ) : Prop := |(m:ℝ) - bestCount f' n| ≤ δ * bestCount f' n

/-- **Near m₀ the variances are of order m₀/n², and no two losses are close.** -/
theorem var_facts (hf : UnitH1 f f') : ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1/2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → n ≤ M → ∀ m m' : ℕ, m ∣ M → m' ∣ M → Close f' δ n m →
      Close f' δ n m' → gVar (lossA f n M m) 0 ≤ C * (bestCount f' n / n ^ 2) ∧
        (m ≠ m' → c * (bestCount f' n / n ^ 2) ≤
          gVar (lossA f n M m) 0 - gCov (lossA f n M m) 0 (lossA f n M m') 0) := by
  obtain ⟨C0, hC0, hcov⟩ := lossA_cov hf
  obtain ⟨Q, hQ, hdiag⟩ := quadJ_diag hf lossWeights_far
  obtain ⟨c0, hc0, η, hη, m₁, hgap⟩ := quadJ_gap hf
  set δ := min (1/2) (min (η / 4) (c0 / (8 * Q))) with hδ
  have hδ0 : 0 < δ := by positivity
  have d1 : δ ≤ 1/2 := min_le_left _ _
  have d2 : 4 * δ ≤ η := by
    have : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have d3 : 8 * Q * δ ≤ c0 := by
    have : δ ≤ c0 / (8 * Q) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hA := energy_pos hf
  refine ⟨3 * Q + 1, by positivity, c0 / 4, by positivity, δ, hδ0, d1, ?_⟩
  filter_upwards [(best_tendsto hf).eventually_ge_atTop (4 + 6 / slopeEnergy f' + 2 * m₁ +
    258 * C0 + 2064 * C0 / c0), eventually_ge_atTop 1] with n hbig hn M hM hnM
  set b := bestCount f' n
  have p1 : 0 < 6 / slopeEnergy f' := by positivity
  have p2 : 0 ≤ 2 * (m₁:ℝ) := by positivity
  have p3 : 0 < 258 * C0 := by positivity
  have p4 : 0 < 2064 * C0 / c0 := by positivity
  have hb4 : 4 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hnM' : (n:ℝ) ≤ M := by exact_mod_cast hnM
  have hcube : (n:ℝ) ≤ b ^ 4 := by
    have h1 := best_cube hf n
    have h2 : 6 / slopeEnergy f' ≤ b := by linarith
    rw [div_le_iff₀ hA] at h2
    refine le_of_mul_le_mul_left ?_ hA
    calc slopeEnergy f' * n = 6 * b ^ 3 := h1.symm
      _ ≤ b * slopeEnergy f' * b ^ 3 := by gcongr
      _ = _ := by ring
  set k := ⌊b / 2⌋₊
  have hk1 : (k:ℝ) ≤ b / 2 := Nat.floor_le (by positivity)
  have hk2 : b / 4 ≤ k := by have := Nat.lt_floor_add_one (b / 2); linarith
  have hk0 : (0:ℝ) < k := by linarith
  have hk0' : 0 < k := by exact_mod_cast hk0
  have near {m : ℕ} (h : Close f' δ n m) : b / 2 ≤ m ∧ (m:ℝ) ≤ 3 / 2 * b := by
    have h1 : |(m:ℝ) - b| ≤ 1 / 2 * b := h.trans (by gcongr)
    rw [abs_le] at h1; constructor <;> linarith [h1.1, h1.2]
  have hE : C0 * (1 / (n:ℝ) ^ 2 + 1 / (n * M * k) + 1 / (n * k ^ 4)) ≤ 258 * C0 * (1 / n ^ 2) := by
    have e1 : 1 / ((n:ℝ) * M * k) ≤ 1 / n ^ 2 := by
      have : (1:ℝ) ≤ k := by exact_mod_cast hk0'
      gcongr
      calc (n:ℝ) ^ 2 = n * n * 1 := by ring
        _ ≤ _ := by gcongr
    have e2 : 1 / ((n:ℝ) * k ^ 4) ≤ 256 * (1 / n ^ 2) := by
      calc _ ≤ 1 / ((n:ℝ) * (b / 4) ^ 4) := by gcongr
        _ = 256 / (n * b ^ 4) := by field_simp; norm_num
        _ ≤ 256 / (n * n) := by gcongr
        _ = _ := by ring
    calc _ ≤ C0 * (1 / (n:ℝ) ^ 2 + 1 / n ^ 2 + 256 * (1 / n ^ 2)) := by gcongr
      _ = _ := by ring
  have hE1 : 258 * C0 * (1 / (n:ℝ) ^ 2) ≤ b / n ^ 2 := by
    rw [mul_one_div]; gcongr; linarith
  have hE2 : 2 * (258 * C0 * (1 / (n:ℝ) ^ 2)) ≤ c0 / 4 * (b / n ^ 2) := by
    have h1 : 2064 * C0 / c0 ≤ b := by linarith
    rw [div_le_iff₀ hc0] at h1
    calc _ = 516 * C0 / (n:ℝ) ^ 2 := by ring
      _ ≤ (c0 / 4 * b) / n ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  intro m m' hd hd' hm hm'
  obtain ⟨a1, a2⟩ := near hm
  obtain ⟨a3, a4⟩ := near hm'
  have m0 : (0:ℝ) < m := by linarith
  have m0' : (0:ℝ) < m' := by linarith
  have m1 : 0 < m := by exact_mod_cast m0
  have m1' : 0 < m' := by exact_mod_cast m0'
  have km : k ≤ m := by exact_mod_cast hk1.trans a1
  have km' : k ≤ m' := by exact_mod_cast hk1.trans a3
  have v1 := abs_le.1 ((hcov hn m1 m1 hM hd hd k hk0' km km).trans hE)
  have q1 := (le_abs_self _).trans (hdiag m m1)
  constructor
  · have h1 : 2 * m / (n:ℝ) ^ 2 * quadJ 0 lossWeights f m m ≤ 3 * Q * (b / n ^ 2) := by
      calc _ ≤ 2 * (3 / 2 * b) / (n:ℝ) ^ 2 * Q :=
            mul_le_mul (by gcongr) q1 (quadJ_loss_mono hf m m).1 (by positivity)
        _ = _ := by ring
    rw [gVar]; linarith [v1.2]
  · intro hne
    have v2 := abs_le.1 ((hcov hn m1 m1' hM hd hd' k hk0' km km').trans hE)
    have hdist : |(m':ℝ) - m| ≤ 2 * δ * b := by
      have h1 := abs_le.1 hm
      have h2 := abs_le.1 hm'
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hη' : |1 - (m:ℝ) / m'| ≤ η := by
      rw [one_sub_div m0'.ne', abs_div, abs_of_pos m0', div_le_iff₀ m0']
      calc _ ≤ 2 * δ * b := hdist
        _ = 4 * δ * (b / 2) := by ring
        _ ≤ η * m' := by gcongr
    have hm₁ : m₁ ≤ m := by
      have : (m₁:ℝ) ≤ m := by linarith
      exact_mod_cast this
    have g1 := hgap m m' hm₁ m1 m1' hne hη'
    obtain ⟨g2, g3⟩ := quadJ_loss_mono hf m m'
    set J := quadJ 0 lossWeights f m m
    set J' := quadJ 0 lossWeights f m m'
    have h1 : c0 * b ≤ 2 * m * (J - J') := by
      calc _ = 2 * (b / 2) * c0 := by ring
        _ ≤ _ := by gcongr
    have h2 : 2 * ((m':ℝ) - m) * J' ≤ c0 / 2 * b := by
      calc _ ≤ 2 * (2 * δ * b) * Q := by
            gcongr
            exacts [(le_abs_self _).trans hdist, g3.trans q1]
        _ = 8 * Q * δ * (b / 2) := by ring
        _ ≤ c0 * (b / 2) := by gcongr
        _ = _ := by ring
    have h3 : c0 / 2 * (b / n ^ 2) ≤ 2 * m / (n:ℝ) ^ 2 * J - 2 * m' / n ^ 2 * J' := by
      calc _ = (c0 / 2 * b) / (n:ℝ) ^ 2 := by ring
        _ ≤ (2 * m * J - 2 * m' * J') / (n:ℝ) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    rw [gVar]; linarith [v1.1, v2.2]

end OracleCount.RegularSecond.Gap
