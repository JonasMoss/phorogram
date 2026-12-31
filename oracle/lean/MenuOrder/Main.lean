import MenuOrder.Lower
import MenuLower.Main

/-! # How much a menu of G knots must lose

`menu_excess`: let f be a density in H¹[0,1] that is not uniform. For all large n and every menu M of
at most G ≥ n^(1/3) knots chosen before the sample, the mean loss with knots in M ∪ {0,1} exceeds the
mean loss with free knots by at least c min((nG)^(-1/2), 1/G). G may depend on n in any way. -/

open MeasureTheory Set Real Filter
noncomputable section
namespace OracleCount.MenuOrder
open GeneralPilot (sampleLaw oracleLoss oracleLoss_ext oracleLoss_eq oracle_risk)
open SharpRisk (knotLoss knotLoss_ext)

variable {f : ℝ → ℝ}

/-- **Every menu, for all G ≥ n^(1/3).** `knotLoss f X (M ∪ {0,1})` is the least integrated squared
error of the histograms of X with knots in M ∪ {0,1}, and `oracleLoss f X` that of all histograms. -/
theorem menu_excess (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 → M.card ≤ G →
        c * min (1/√(n*G)) (1/G) ≤ ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n -
          ∫ X, oracleLoss f X ∂sampleLaw f n := by
  have hne' : ∃ x ∈ Icc (0:ℝ) 1, ext f x ≠ 1 := by
    push Not at hne
    obtain ⟨x, hx, h1⟩ := hne
    exact ⟨x, hx, by rwa [ext_eq hx]⟩
  obtain ⟨c, hc, H⟩ := dens_lower h.dens hne'
  obtain ⟨C, -, hO⟩ := oracle_risk h
  refine ⟨c, hc, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with n hn hn1 G hG M hM hcard
  obtain ⟨F, hF, h1, h2⟩ := hn G hG M hcard
  rw [h.law_ext] at hF h1 h2
  have i1 := MenuLower.menu_integrable h hn1 hM
  have i2 := (hO n hn1).1
  rw [← integral_sub i1 i2]
  refine h1.trans (integral_mono_ae hF (i1.sub i2) ?_)
  filter_upwards [h2] with X hX
  have := hX (oracleLoss f X) fun Q hQ => by
    rw [oracleLoss_eq h]; exact ciInf_le (infLoss_bdd h.dens.cont X) ⟨Q, hQ⟩
  rwa [knotLoss_ext] at this

/-- The two ranges of G. -/
theorem menu_excess_ranges (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 → M.card ≤ G →
        (G ≤ n → c/√(n*G) ≤ ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n -
          ∫ X, oracleLoss f X ∂sampleLaw f n) ∧
        (n ≤ G → c/G ≤ ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n -
          ∫ X, oracleLoss f X ∂sampleLaw f n) := by
  obtain ⟨c, hc, H⟩ := menu_excess h hne
  refine ⟨c, hc, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with n hn hn1 G hG M hM hcard
  have h1 := hn G hG M hM hcard
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hG0 : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  constructor <;> intro hle <;> have hle : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.2 hle
  · have h2 : (G:ℝ) ≤ √(n*G) := Real.le_sqrt_of_sq_le (by nlinarith)
    rwa [min_eq_left (one_div_le_one_div_of_le hG0 h2), mul_one_div] at h1
  · have h2 : √(n*G) ≤ G := Real.sqrt_le_iff.2 ⟨hG0.le, by nlinarith⟩
    rwa [min_eq_right (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) h2),
      mul_one_div] at h1

/-- The hypotheses hold for the density 1/2 + x. -/
example : ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 → M.card ≤ G →
        c * min (1/√(n*G)) (1/G) ≤ ∫ X, knotLoss density X (M ∪ {0,1}) ∂sampleLaw density n -
          ∫ X, oracleLoss density X ∂sampleLaw density n :=
  menu_excess density_h1 fun h => by
    have := h 0 (by norm_num)
    norm_num [density] at this

end OracleCount.MenuOrder
