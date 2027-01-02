module

public import RegularSecond.LineFormula.Sample

/-! # Some grid gains nearly the formula

This half needs no condition on the tails. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
open Noise LineFormula Upper Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- **Thinning.** A spaced sublist of prescribed size loses little of the level. -/
theorem thin {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) {T : ℕ} (hT : 0 < T) : ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset ℕ, (S.card : ℝ) ≤ 6 * lineCount f' n → 0 < S.card → ∃ S' ⊆ S,
      (∀ m ∈ S', ∀ m' ∈ S', m ≠ m' → (T:ℝ) ≤ |(m:ℝ) - m'|) ∧ 0 < S'.card ∧
      (S'.card : ℝ) ≤ lineCount f' n ^ (1 - 2 * (e ^ 2 / 8)) ∧
      lev (lineCount f' n) S.card ≤ lev (lineCount f' n) S'.card + e := by
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  filter_upwards [scale_facts hΩ hf (max 1 (log (12 * T) / (e ^ 2 / 2)))]
    with n ⟨hn, hb1, _, hl, _⟩ S h6 hS0
  have hl1 := (le_max_left _ _).trans hl
  have hl2 := (le_max_right _ _).trans hl
  rw [div_le_iff₀ (by positivity)] at hl2
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨S₁, hS₁, hc, hdist⟩ := exists_spaced S hT
  have hS₁0 : 0 < S₁.card := by
    by_contra h
    have : S₁.card = 0 := by omega
    rw [this] at hc; omega
  have hcS : (0:ℝ) < S.card := by exact_mod_cast hS0
  have hc' : (S.card:ℝ) ≤ T * S₁.card := by exact_mod_cast hc
  set x := b ^ (1 - 2 * (e ^ 2 / 8))
  have hx1 : 1 ≤ x := one_le_rpow hb1.le (by nlinarith)
  -- it suffices that the logarithm drops by little
  suffices H : ∃ S' ⊆ S₁, 0 < S'.card ∧ (S'.card : ℝ) ≤ x ∧
      log S.card ≤ log S'.card + (log (12 * T) + e ^ 2 / 4 * log b) by
    obtain ⟨S', hS', h1, h2, h3⟩ := H
    refine ⟨S', hS'.trans hS₁, fun m hm m' hm' => hdist m (hS' hm) m' (hS' hm'), h1, h2, ?_⟩
    refine lev_add (by linarith) he.le (log_natCast_nonneg _) (h3.trans ?_)
    have : 0 ≤ log b := by linarith
    nlinarith
  have hlb : 0 ≤ e ^ 2 / 4 * log b := by have : 0 ≤ log b := by linarith
                                         positivity
  rcases le_or_gt (S₁.card : ℝ) x with h | h
  · refine ⟨S₁, le_rfl, hS₁0, h, ?_⟩
    have h1 : (0:ℝ) < S₁.card := by exact_mod_cast hS₁0
    have h2 := log_le_log hcS hc'
    rw [log_mul hT0.ne' h1.ne'] at h2
    have h3 : log (T:ℝ) ≤ log (12 * T) := log_le_log hT0 (by linarith)
    linarith
  · obtain ⟨S', hS', h1⟩ := Finset.exists_subset_card_eq (s := S₁) (n := ⌊x⌋₊)
      (by exact_mod_cast (Nat.floor_le (by linarith)).trans h.le)
    have h2 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
    have h2' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h2
    refine ⟨S', hS', by omega, by rw [h1]; exact Nat.floor_le (by linarith), ?_⟩
    rw [h1]
    have h3 : x ≤ 2 * ⌊x⌋₊ := by have := Nat.lt_floor_add_one x; linarith
    have h4 : b * 1 = x * b ^ (e ^ 2 / 4) := by
      rw [← rpow_add hb0, mul_one, show 1 - 2 * (e ^ 2 / 8) + e ^ 2 / 4 = 1 by ring, rpow_one]
    have h5 : (S.card:ℝ) ≤ ⌊x⌋₊ * (12 * T * b ^ (e ^ 2 / 4)) := by
      calc (S.card:ℝ) ≤ 6 * (b * 1) := by linarith
        _ = 6 * (x * b ^ (e ^ 2 / 4)) := by rw [h4]
        _ ≤ 6 * (2 * ⌊x⌋₊ * b ^ (e ^ 2 / 4)) := by gcongr
        _ = ⌊x⌋₊ * (12 * b ^ (e ^ 2 / 4)) * 1 := by ring
        _ ≤ ⌊x⌋₊ * (12 * b ^ (e ^ 2 / 4)) * T := by gcongr
        _ = _ := by ring
    have h6 := log_le_log hcS h5
    rwa [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow hb0] at h6

/-- The loss of one grid is close to its risk, in mean. -/
theorem loss_dev {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ h a, 0 < h →
    1 / h ≤ 2 * lineCount f' n →
    Integrable (fun X : Fin n → ℝ => |loss f h a X - risk f n h a|) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, |loss f h a X - risk f n h a| ∂sampleLaw f n ≤ ε * lineScale f f' n := by
  have hw := weak hΩ hf
  have hQ := sq_pos hf
  obtain ⟨C, hC, hcube⟩ := cube_le hΩ hf
  filter_upwards [scale_facts hΩ hf (max (max 1 C) ((8 * (∫ x, f x ^ 2) + 32) /
    (ε ^ 2 * ∫ x, f x ^ 2)))] with n ⟨hn, hb1, hbC, hl, hγ⟩ h a hh hh2
  have hp := hw.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcu := hcube n
  obtain ⟨i1, i2⟩ := loss_var (a := a) hw hh hn
  have hb1' := (le_max_left _ _).trans ((le_max_left _ _).trans hbC)
  have hbC := (le_max_right _ _).trans ((le_max_left _ _).trans hbC)
  have hl := (le_max_right _ _).trans hl
  rw [div_le_iff₀ (by positivity)] at hl
  set b := lineCount f' n
  set Q := ∫ x, f x ^ 2 with hQd
  have hb0 : 0 < b := by linarith
  have hbn : b ≤ n := by
    have : C * b ≤ C * n := by
      rw [← hcu]
      calc C * b ≤ (b * b) * b := by gcongr; nlinarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hC
  have hh0 : 0 ≤ 1 / h := by positivity
  have hγ2 : lineScale f f' n ^ 2 = Q * (b * log b) / n ^ 2 := by
    have : 0 ≤ log b := log_nonneg hb1.le
    rw [lineScale, div_pow, mul_pow, sq_sqrt hQ.le, sq_sqrt (by positivity)]
  have h1 : ∫ X : Fin n → ℝ, (loss f h a X - risk f n h a) ^ 2 ∂sampleLaw f n ≤
      (ε * lineScale f f' n) ^ 2 := by
    refine i2.trans ?_
    rw [mul_pow, hγ2]
    calc (1 / ((n:ℝ) ^ 2 * h)) ^ 2 * (4 * n ^ 2 * (h * Q) + 8 * n)
        = 4 * Q * (1 / h) / n ^ 2 + 8 * (1 / h) * (1 / h) / n ^ 3 := by field_simp
      _ ≤ 4 * Q * (2 * b) / n ^ 2 + 8 * (2 * b) * (2 * n) / n ^ 3 := by
          gcongr; exact hh2.trans (by linarith)
      _ = (8 * Q + 32) * b / n ^ 2 := by field_simp; ring
      _ ≤ log b * (ε ^ 2 * Q) * b / n ^ 2 := by gcongr
      _ = _ := by ring
  have hm : AEStronglyMeasurable (fun X : Fin n → ℝ => loss f h a X - risk f n h a)
      (sampleLaw f n) := ((measurable_loss hh hw.sq n).sub_const _).aestronglyMeasurable
  have h2 : MemLp (fun X : Fin n → ℝ => loss f h a X - risk f n h a) 2 (sampleLaw f n) :=
    (memLp_two_iff_integrable_sq hm).mpr i1
  refine ⟨(h2.integrable one_le_two).abs, ?_⟩
  have h3 : (∫ X : Fin n → ℝ, |loss f h a X - risk f n h a| ∂sampleLaw f n) ^ 2 ≤
      ∫ X : Fin n → ℝ, (loss f h a X - risk f n h a) ^ 2 ∂sampleLaw f n := by
    have := sq_setIntegral_le (S := univ) (μ := sampleLaw f n) (by finiteness)
      (g := fun X : Fin n → ℝ => |loss f h a X - risk f n h a|)
      (by rw [Measure.restrict_univ]; exact h2.abs)
    simpa using this
  exact abs_le_of_sq_le_sq' (h3.trans h1) (by positivity) |>.2

end LineH1
end OracleCount.RegularSecond
