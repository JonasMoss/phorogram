module

public import RegularSecond.LineFormula.ListLower
public import RegularSecond.LineFormula.Couple

/-! # From the Gaussian model to the sample -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineFormula
open Upper Formula

/-- Finitely many grids have a common set of cut points. -/
theorem exists_cut (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (S : Finset (ℝ × ℝ)) (hS : ∀ G ∈ S, 0 < G.1) :
    ∃ P : Finset ℝ, ∀ G ∈ S, Cut f n l P G := by
  classical
  refine ⟨S.biUnion fun G => (heavyF f n l G.1 G.2).biUnion fun j =>
    {G.2 + j * G.1, G.2 + (j + 1) * G.1}, fun G hG => ⟨hS G hG, fun j hj => ⟨?_, ?_⟩⟩⟩ <;>
  · simp only [Finset.mem_biUnion]
    exact ⟨G, hG, j, hj, by simp⟩

/-- The statistic of the heavy bins, as a function of the centred counts at the cut points. -/
def heavyS (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (P : Finset ℝ) (G : ℝ × ℝ) (z : P → ℝ) : ℝ :=
  (gridFam f n l G.1 G.2).stat (dlaw f) n ((gridFam f n l G.1 G.2).inc z)

theorem measurable_heavyS (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (P : Finset ℝ) (G : ℝ × ℝ) :
    Measurable (heavyS f n l P G) := by
  unfold heavyS Fam.stat Fam.inc
  refine Finset.measurable_sum _ fun j _ => (((?_ : Measurable _).pow_const 2).sub_const _).const_mul _
  fun_prop

/-- One-sided stability. -/
theorem heavyS_stable {f : ℝ → ℝ} (hf : WeakDensity f) {n : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {P : Finset ℝ} {G : ℝ × ℝ} (hG : Cut f n l P G) {z z' : P → ℝ} {Δ θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hz : ∀ s, |z s - z' s| ≤ Δ) : -heavyS f n l P G z ≤
      max (-heavyS f n l P G z') 0 + (θ * (1 / G.1 / n) + 8 / θ * Δ ^ 2 * (1 / G.1 / (n * l))) := by
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh := hG.1
  have h := Fam.stat_close (ν := dlaw f) (n := n) (c := 1 / (n ^ 2 * G.1)) (l := l) hG.good
    (fun _ _ => le_rfl) hl (by positivity)
    (fun j hj => (mem_heavyF hf hl hh).mp hj) hθ hz
  change |heavyS f n l P G z - heavyS f n l P G z'| ≤ θ * (heavyS f n l P G z' + _) + _ at h
  have h1 := (abs_le.mp h).1
  have e1 : 1 / ((n:ℝ) ^ 2 * G.1) * n = 1 / G.1 / n := by field_simp
  have e2 : 1 / ((n:ℝ) ^ 2 * G.1) * (n / l) = 1 / G.1 / (n * l) := by field_simp
  rw [e1, e2] at h1
  have h2 : (1 / θ + 1) * (4 * Δ ^ 2) * (1 / G.1 / (n * l)) ≤
      8 / θ * Δ ^ 2 * (1 / G.1 / (n * l)) := by
    have : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
    have h3 : (1 / θ + 1) * (4 * Δ ^ 2) ≤ 8 / θ * Δ ^ 2 := by
      calc _ ≤ (1 / θ + 1 / θ) * (4 * Δ ^ 2) := by gcongr
        _ = _ := by ring
    gcongr
  have h4 : -heavyS f n l P G z' - θ * -heavyS f n l P G z' ≤ max (-heavyS f n l P G z') 0 := by
    rcases le_total 0 (-heavyS f n l P G z') with h5 | h5
    · exact (sub_le_self _ (by positivity)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _); nlinarith
  linarith

end LineFormula

namespace LineH1
open Noise LineFormula Upper Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- Powers of m₀ dominate logarithms of n. -/
theorem log_le : ∀ᶠ n : ℕ in atTop, log n ≤ 4 * log (lineCount f' n) := by
  have hA := slope_pos hΩ hf
  filter_upwards [scale_facts hΩ hf (6 / ∫ x, f' x ^ 2)] with n ⟨hn, hb1, hb, _⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := count_cube hΩ hf n
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  rw [div_le_iff₀ hA] at hb
  have h2 : (n:ℝ) ≤ b ^ 4 := by
    have : b ^ 4 = b * (∫ x, f' x ^ 2) * n / 6 := by rw [pow_succ, h1]; ring
    rw [this, le_div_iff₀ (by norm_num)]; nlinarith
  have := log_le_log hn' h2
  rwa [log_pow] at this

/-- n is about m₀³. -/
theorem cube_le : ∃ C > (0:ℝ), ∀ n : ℕ, lineCount f' n ^ 3 = C * n :=
  ⟨(∫ x, f' x ^ 2) / 6, by have := slope_pos hΩ hf; positivity, fun n => by
    rw [count_cube hΩ hf]; ring⟩

/-- **The statistics of the heavy bins hardly change.** -/
theorem heavy_stable {ρ ε B : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hB : 0 ≤ B) : ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℝ, ∀ G : ℝ × ℝ, 1 / G.1 ≤ 2 * lineCount f' n →
    Cut f n (lineCount f' n ^ (1 + ρ)) P G → ∀ z z' : P → ℝ, (∀ s, |z s - z' s| ≤ B * log n) →
    -heavyS f n (lineCount f' n ^ (1 + ρ)) P G z ≤
      max (-heavyS f n (lineCount f' n ^ (1 + ρ)) P G z') 0 + ε * lineScale f f' n := by
  have hb := count_tendsto hΩ hf
  have hQ := sq_pos hf
  have h3 := hb.eventually ((isLittleO_log_rpow_atTop (show 0 < ρ / 2 by positivity)).bound
    (show 0 < 1 / (4 * B + 1) by positivity))
  filter_upwards [log_le hΩ hf, h3, scale_facts hΩ hf (max 1 ((18 / ε) ^ 2 / ∫ x, f x ^ 2))]
    with n h1 h2 ⟨hn, hb1, _, hl, _⟩ P G hG hC z z' hz
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl1 := (le_max_left _ _).trans hl
  have hl2 := (le_max_right _ _).trans hl
  rw [div_le_iff₀ hQ] at hl2
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hsb : 1 ≤ √b := one_le_sqrt.mpr hb1.le
  have hlog : 0 ≤ log (n:ℝ) := log_natCast_nonneg n
  simp only [Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (by linarith : 0 ≤ log b), abs_of_nonneg (by positivity)] at h2
  have hΔ : (B * log n) ^ 2 ≤ b ^ ρ := by
    have e : b ^ ρ = (b ^ (ρ / 2)) ^ 2 := by rw [← rpow_natCast, ← rpow_mul hb0.le]; norm_num
    rw [e]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h5 : 0 ≤ b ^ (ρ / 2) := by positivity
    calc B * log n ≤ B * (4 * (1 / (4 * B + 1) * b ^ (ρ / 2))) := by gcongr; linarith
      _ = 4 * B / (4 * B + 1) * b ^ (ρ / 2) := by ring
      _ ≤ 1 * b ^ (ρ / 2) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  refine (heavyS_stable (weak hΩ hf) hn (by positivity) hC (θ := (√b)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ hsb) hz).trans (add_le_add le_rfl ?_)
  have hsq : √b * √b = b := mul_self_sqrt hb0.le
  have hG0 : 0 < 1 / G.1 := by have := hC.1; positivity
  calc (√b)⁻¹ * (1 / G.1 / n) + 8 / (√b)⁻¹ * (B * log n) ^ 2 * (1 / G.1 / (n * b ^ (1 + ρ)))
      ≤ (√b)⁻¹ * (2 * b / n) + 8 / (√b)⁻¹ * b ^ ρ * (2 * b / (n * b ^ (1 + ρ))) := by gcongr
    _ = 18 * √b / n := by
        rw [rpow_add hb0, rpow_one]
        have : b ^ ρ ≠ 0 := by positivity
        field_simp
        nlinarith
    _ ≤ ε * lineScale f f' n := by
        have k : 18 ≤ ε * (√(∫ x, f x ^ 2) * √(log b)) := by
          rw [← sqrt_mul (by positivity), ← div_le_iff₀' hε]
          exact le_sqrt_of_sq_le (by linarith)
        rw [lineScale, ← mul_div_assoc, sqrt_mul hb0.le]
        refine div_le_div_of_nonneg_right ?_ hn'.le
        calc _ ≤ ε * (√(∫ x, f x ^ 2) * √(log b)) * √b := by gcongr
          _ = _ := by ring

end LineH1
end OracleCount.RegularSecond
