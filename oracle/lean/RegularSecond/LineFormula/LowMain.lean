module

public import RegularSecond.LineFormula.Low

/-! # The lower half of the formula in probability -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineFormula

/-- Every near-optimal grid has a representative in the same unit cell
of inverse widths. The excess is measured in units of loss. -/
def Covers (f v : ℝ → ℝ) (B A : Set (ℝ × ℝ)) (n : ℕ) (d : ℝ) : Prop :=
  ∀ m : ℕ, ∀ G ∈ B, m ≤ 1/G.1 → 1/G.1 < m+1 →
    risk f n G.1 G.2 ≤ bestRisk B f n + 2*lineScale f v n →
    ∃ F ∈ A, m ≤ 1/F.1 ∧ 1/F.1 < m+1 ∧ risk f n F.1 F.2 ≤ risk f n G.1 G.2 + d

/-- A varying subfamily retains all competitive cells at vanishing cost. -/
def Represents (f v : ℝ → ℝ) (B : Set (ℝ × ℝ)) (A : ℕ → Set (ℝ × ℝ)) : Prop :=
  (∀ n, A n ⊆ B) ∧ ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
    Covers f v B (A n) n (ε * lineScale f v n)

end LineFormula
namespace LineH1
open Noise LineFormula Upper Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
  {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
include hΩ hf h𝒢

/-- One grid with nearly the least risk, whose loss is close to its risk in mean. -/
theorem good_grid {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ G ∈ 𝒢, 0 < G.1 ∧
    risk f n G.1 G.2 ≤ bestRisk 𝒢 f n + ε * lineScale f f' n ∧
    Integrable (fun X : Fin n → ℝ => |loss f G.1 G.2 X - risk f n G.1 G.2|) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, |loss f G.1 G.2 X - risk f n G.1 G.2| ∂sampleLaw f n ≤
      ε * lineScale f f' n := by
  filter_upwards [loss_dev hΩ hf hε, scale_facts hΩ hf 1,
    level_window hΩ hf h𝒢 one_pos ε hε.le] with n h1 ⟨hn, hb1, _, _, hγ⟩ h2
  obtain ⟨G, hG, hr⟩ := exists_risk h𝒢 f n (show 0 < ε * lineScale f f' n by positivity)
  have hF := fits_of_mem h𝒢 hG
  have h3 := (abs_le.mp (h2 _ _ hF hr)).2
  obtain ⟨i1, i2⟩ := h1 G.1 G.2 hF.1 (by linarith)
  exact ⟨G, hG, hF.1, hr, i1, i2⟩

variable {A : ℕ → Set (ℝ × ℝ)}

/-- A nearly optimal representative with small mean fluctuation. -/
theorem good_rep (ha : Represents f f' 𝒢 A) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ G ∈ A n, 0 < G.1 ∧
    risk f n G.1 G.2 ≤ bestRisk 𝒢 f n + ε * lineScale f f' n ∧
    Integrable (fun X : Fin n → ℝ => |loss f G.1 G.2 X - risk f n G.1 G.2|) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, |loss f G.1 G.2 X - risk f n G.1 G.2| ∂sampleLaw f n ≤
      ε * lineScale f f' n := by
  filter_upwards [loss_dev hΩ hf hε, scale_facts hΩ hf 1, ha.2 _ (half_pos hε),
    level_window hΩ hf h𝒢 one_pos ε hε.le] with n h1 ⟨hn, hb1, _, _, hγ⟩ h3 h2
  obtain ⟨G,hG,hr⟩ := exists_risk h𝒢 f n (show 0 < ε/2 * lineScale f f' n by positivity)
  have hp := (fits_of_mem h𝒢 hG).1
  obtain ⟨F,hF,_,_,hb⟩ := h3 _ G hG (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _)
    (hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hγ.le)))
  have hF' := fits_of_mem h𝒢 (ha.1 n hF)
  have hk : risk f n F.1 F.2 ≤ bestRisk 𝒢 f n + ε * lineScale f f' n := by linarith
  have hh := (abs_le.mp (h2 _ _ hF' hk)).2
  obtain ⟨i1,i2⟩ := h1 _ _ hF'.1 (by linarith)
  exact ⟨F,hF,hF'.1,hk,i1,i2⟩

/-- **Some grid gains nearly Φ_n.** -/
theorem rep_lower (ha : Represents f f' 𝒢 A) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∀ G ∈ A n, bestRisk 𝒢 f n - (lineValue 𝒢 f f' n - ε) * lineScale f f' n <
      loss f G.1 G.2 X} ≤ ENNReal.ofReal ε := by
  classical
  set e := ε / 8 with he
  have he0 : 0 < e := by positivity
  obtain ⟨ω, hω, hω1, T, hT, hlow⟩ := sample_lower hΩ hf (ε := e) (d := 3 / 4 * e ^ 2)
    (ρ := e ^ 2 / 8) he0 (by positivity) (by positivity) (by nlinarith) (by linarith)
  filter_upwards [hlow, ha.2 e he0, good_rep hΩ hf h𝒢 ha (show 0 < ε * e by positivity)
      (by nlinarith),
    scale_facts hΩ hf 1, value_facts hΩ hf h𝒢 one_pos, level_window hΩ hf h𝒢 hω 3 (by norm_num),
    level_le hΩ hf h𝒢 one_pos, level_count_le hΩ hf h𝒢,
    thin hΩ hf he0 (by linarith) (show 0 < ⌈T⌉₊ + 1 by omega)]
    with n h1 hrep ⟨G₀, hG₀, hG0, hr, i1, hD⟩ ⟨hn, hb1, _, hlb, hγ⟩ ⟨_, h3, h4, _⟩ h5 h6 h7 h8
  have := (weak hΩ hf).isProbability_sample n
  set b := lineCount f' n
  set γ := lineScale f f' n
  set U := bestRisk 𝒢 f n
  set Φ := lineValue 𝒢 f f' n with hΦ
  have hb0 : 0 < b := by linarith
  have hlb0 : 0 < log b := by linarith
  have heε : ε * e ≤ e := by nlinarith
  rcases le_or_gt Φ (ε / 2) with hs | hs
  · -- the value is small: one grid is enough
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw f n)
      (.of_forall fun X => abs_nonneg (loss f G₀.1 G₀.2 X - risk f n G₀.1 G₀.2)) i1 (e * γ)
    have h7 : (sampleLaw f n).real {X | e * γ ≤ |loss f G₀.1 G₀.2 X - risk f n G₀.1 G₀.2|} ≤ ε := by
      refine le_of_mul_le_mul_left ((hM.trans hD).trans_eq ?_) (show 0 < e * γ by positivity)
      ring
    refine le_trans (measure_mono fun X hX => ?_) ((ofReal_measureReal (by finiteness)).symm.trans_le
      (ENNReal.ofReal_le_ofReal h7))
    have h8 : U - (Φ - ε) * γ < loss f G₀.1 G₀.2 X := hX G₀ hG₀
    have h9 := le_abs_self (loss f G₀.1 G₀.2 X - risk f n G₀.1 G₀.2)
    have : Φ * γ ≤ ε / 2 * γ := by gcongr
    have : 0 < e * γ := by positivity
    have : ε * e * γ ≤ e * γ := by gcongr
    change e * γ ≤ _
    have : ε * γ = 8 * (e * γ) := by simp only [he]; ring
    linarith
  · have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
    obtain ⟨⟨t, ht⟩, htΦ⟩ := exists_lt_of_lt_ciSup (show Φ - e < lineValue 𝒢 f f' n by
      rw [← hΦ]; linarith)
    change Φ - e < lev b (lineLevel 𝒢 f f' n t) - t at htΦ
    have ht2 : t ≤ 2 := by
      by_contra h
      have := (h6 t ht).2 (not_le.mp h).le
      linarith
    obtain ⟨S, hS, hc⟩ := level_set hΩ hf h𝒢 hn t
    have h7 := h7 t ht
    rw [← hc] at htΦ h7
    have hlS : e < lev b S.card := by linarith
    have hS0 : 0 < S.card := by
      by_contra h
      have : S.card = 0 := by omega
      rw [this, lev, Nat.cast_zero, log_zero, zero_div, mul_zero, sqrt_zero] at hlS
      linarith
    obtain ⟨S', hS', hsp, hS'0, hS'c, hlS'⟩ := h8 S (h7.trans (by nlinarith)) hS0
    -- one grid for each number in the list
    have rep (m) (hm : m ∈ S') : ∃ G ∈ A n, m ≤ 1/G.1 ∧ 1/G.1 < m+1 ∧
        risk f n G.1 G.2 ≤ U + (t + e)*γ := by
      obtain ⟨F,hF,hx,hy,hr⟩ := (hS m).mp (hS' hm)
      obtain ⟨G,hG,h₁,h₂,h₃⟩ := hrep m F hF hx hy (hr.trans (by gcongr))
      exact ⟨G,hG,h₁,h₂,by linarith⟩
    choose! g hg using rep
    have hinj : InjOn g S' := fun m hm m' hm' h => by
      by_contra hne
      have h9 := hsp m hm m' hm' hne
      obtain ⟨_, a1, a2, _⟩ := hg m hm
      obtain ⟨_, a3, a4, _⟩ := hg m' hm'
      rw [h] at a1 a2
      push_cast at h9
      have := Nat.cast_nonneg (α := ℝ) ⌈T⌉₊
      rcases le_abs.mp h9 with h9 | h9 <;> linarith
    have hcard : (S'.image g).card = S'.card := Finset.card_image_of_injOn hinj
    have hl' : e < lev b S'.card := by linarith
    have hSc : b ^ (3 / 4 * e ^ 2) ≤ S'.card := by
      have h8 := (lt_sqrt he0.le).mp hl'
      rw [← mul_div_assoc, lt_div_iff₀ hlb0] at h8
      rw [← log_le_log_iff (by positivity) (by exact_mod_cast hS'0), log_rpow hb0]
      linarith
    refine le_trans (measure_mono fun X hX => ?_) ((h1 (S'.image g) ?_ ?_ (by rwa [hcard])
      (by rwa [hcard])).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    · intro G hG
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨a0, a1, a2, a3⟩ := hg m hm
      have h9 := hX _ a0
      have h10 : (Φ - e) * γ < (lev b S.card - t) * γ := by gcongr
      have h11 : (lev b S.card) * γ ≤ (lev b S'.card + e) * γ := by gcongr
      rw [hcard]
      change _ < (lev b S'.card - e) * γ
      have : ε * γ = 8 * (e * γ) := by simp only [he]; ring
      have : 0 < e * γ := by positivity
      linarith
    · intro G hG
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨a0, a1, a2, a3⟩ := hg m hm
      have hF := fits_of_mem h𝒢 (ha.1 n a0)
      exact ⟨hF.1, h5 _ _ hF (a3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hγ.le)))⟩
    · intro G hG G' hG' hne
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hG'
      have h9 := hsp m hm m' hm' (fun h => hne (by rw [h]))
      obtain ⟨_, a1, a2, _⟩ := hg m hm
      obtain ⟨_, a3, a4, _⟩ := hg m' hm'
      push_cast at h9
      have := Nat.le_ceil T
      rcases le_abs.mp h9 with h9 | h9
      · exact le_abs.mpr (.inr (by linarith))
      · exact le_abs.mpr (.inl (by linarith))

omit h𝒢 in
theorem represents_self : Represents f f' 𝒢 (fun _ => 𝒢) := by
  refine ⟨fun _ => Subset.rfl, fun ε hε => ?_⟩
  filter_upwards [scale_facts hΩ hf 1] with n h m G hG hx hy _
  have := h.2.2.2.2
  exact ⟨G,hG,hx,hy,le_add_of_nonneg_right (by positivity)⟩

/-- **Some grid gains nearly Φ_n.** -/
theorem value_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∀ G ∈ 𝒢, bestRisk 𝒢 f n - (lineValue 𝒢 f f' n - ε) * lineScale f f' n <
      loss f G.1 G.2 X} ≤ ENNReal.ofReal ε := by
  exact rep_lower hΩ hf h𝒢 (represents_self (𝒢 := 𝒢) hΩ hf) hε hε1

end LineH1
end OracleCount.RegularSecond
