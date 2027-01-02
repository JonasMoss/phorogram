module

public import RegularSecond.LineFormula.Far

/-! # The upper half of the formula, given bounds near m₀

`NearUpper` says that near m₀ no grid of a list gains more than the level of the list, up to a random
variable of small mean. The formula follows from it for every family. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineFormula
open Formula

/-- **Upper bounds near m₀.** Up to ξ, the gains over a list are at most the level, and all gains
are of order γ_n outside an event of probability O(1/n). -/
def NearUpper (𝒢 : Set (ℝ × ℝ)) (f f' : ℝ → ℝ) : Prop := ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∃ K > (0:ℝ),
  ∃ ω > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧ (∀ X, 0 ≤ ξ X) ∧
    ∫ X, ξ X ∂sampleLaw f n ≤ ε * lineScale f f' n ∧
    sampleLaw f n {X | ∃ G ∈ 𝒢, |1 / G.1 - lineCount f' n| ≤ ω * lineCount f' n ∧
      C * lineScale f f' n + ξ X < risk f n G.1 G.2 - loss f G.1 G.2 X} ≤ ENNReal.ofReal (K / n) ∧
    ∀ S : Finset ℕ, (S.card : ℝ) ≤ 6 * lineCount f' n → ∀ 𝒜 ⊆ 𝒢, (∀ G ∈ 𝒜,
      |1 / G.1 - lineCount f' n| ≤ ω * lineCount f' n ∧ ∃ m ∈ S, (m:ℝ) ≤ 1 / G.1 ∧ 1 / G.1 < m + 1) →
      sampleLaw f n {X | ∃ G ∈ 𝒜, (lev (lineCount f' n) S.card + ε) * lineScale f f' n + ξ X <
        risk f n G.1 G.2 - loss f G.1 G.2 X} ≤ ENNReal.ofReal ε

end LineFormula

namespace LineH1
open LineFormula Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
  {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
include hΩ hf h𝒢

/-- **No grid gains more than Φ_n.** -/
theorem value_upper_subset {𝒜₀ : Set (ℝ × ℝ)} (hsub : 𝒜₀ ⊆ 𝒢)
    (H : NearUpper 𝒜₀ f f') : ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∃ K > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧ (∀ X, 0 ≤ ξ X) ∧
    ∫ X, ξ X ∂sampleLaw f n ≤ ε * lineScale f f' n ∧
    sampleLaw f n {X | ∃ G ∈ 𝒜₀, C * lineScale f f' n + ξ X < bestRisk 𝒢 f n - loss f G.1 G.2 X} ≤
      ENNReal.ofReal (K / n) ∧
    sampleLaw f n {X | ∃ G ∈ 𝒜₀, (lineValue 𝒢 f f' n + ε) * lineScale f f' n + ξ X <
      bestRisk 𝒢 f n - loss f G.1 G.2 X} ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨C, hC, H⟩ := H
  refine ⟨C, hC, fun ε hε => ?_⟩
  set e := min (ε / 2) 1
  have he : 0 < e := by positivity
  have he1 : e ≤ ε / 2 := min_le_left _ _
  have he2 : e ≤ 1 := min_le_right _ _
  set K := ⌈3 / e⌉₊
  have hK : 3 ≤ K * e := by
    have := Nat.le_ceil (3 / e)
    rwa [div_le_iff₀ he] at this
  set η := min e (ε / (K + 3))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ e := min_le_left _ _
  have hη2 : (K + 3) * η ≤ ε := by
    calc _ ≤ (K + 3) * (ε / (K + 3)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨K₀, hK₀, ω, hω, hup⟩ := H η hη
  obtain ⟨K₁, hK₁, hfar⟩ := far_loss hΩ hf h𝒢 (show 0 < min ω 1 by positivity)
  refine ⟨K₀ + K₁, by positivity, ?_⟩
  filter_upwards [hup, hfar, scale_facts hΩ hf 8, value_facts hΩ hf h𝒢 one_pos,
    level_count_le hΩ hf h𝒢, eventually_ge_atTop ⌈K₁ / η⌉₊]
    with n ⟨ξ, x1, x2, x3, h1, h2⟩ hfar ⟨hn, hb1, _, hlb, hγ⟩ ⟨_, h3, h4, _⟩ h5 h6
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < lineCount f' n := by linarith
  have hKn : K₁ / n ≤ η := by
    have := Nat.ceil_le.mp h6
    rw [div_le_iff₀ hη] at this
    rw [div_le_iff₀ hn']; linarith
  set b := lineCount f' n
  set γ := lineScale f f' n
  set U := bestRisk 𝒢 f n
  set Φ := lineValue 𝒢 f f' n
  have hbdd : BddBelow (range fun G : 𝒢 => risk f n G.1.1 G.1.2) :=
    ⟨0, by rintro _ ⟨G, rfl⟩; exact integral_nonneg fun _ => loss_nonneg _ _ _ _⟩
  have hUr (G : ℝ × ℝ) (hG : G ∈ 𝒢) : U ≤ risk f n G.1 G.2 := ciInf_le hbdd (⟨G, hG⟩ : 𝒢)
  refine ⟨ξ, x1, x2, x3.trans (by gcongr; linarith), ?_, ?_⟩
  · refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 hfar).trans
      (le_of_eq ?_)))
    · obtain ⟨G, hG, hX⟩ := hX
      have hCγ : 0 < C * γ := by positivity
      by_cases hw : |1 / G.1 - b| ≤ ω * b
      · refine .inl ⟨G, hG, hw, ?_⟩
        have := hUr G (hsub hG)
        change C * γ + ξ X < U - _ at hX
        change C * γ + ξ X < _
        linarith
      · refine .inr ⟨G, hsub hG, ?_, ?_⟩
        · have : min ω 1 * b ≤ ω * b := by gcongr; exact min_le_left _ _
          linarith
        · have := x2 X
          change C * γ + ξ X < U - _ at hX
          linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
  -- the levels
  have hlv (k : ℕ) : ∃ S : Finset ℕ, (∀ m : ℕ, m ∈ S ↔ ∃ G ∈ 𝒢, (m:ℝ) ≤ 1 / G.1 ∧ 1 / G.1 < m + 1 ∧
      risk f n G.1 G.2 ≤ U + (k * e) * γ) ∧ S.card = lineLevel 𝒢 f f' n (k * e) :=
    level_set hΩ hf h𝒢 hn _
  choose S hS hSc using hlv
  let S' (k : ℕ) : Finset ℕ := (S k).filter fun m => (m:ℝ) ≤ 2 * b
  have hS'c (k : ℕ) : ((S' k).card : ℝ) ≤ 6 * b := by
    have h7 : S' k ⊆ Finset.range (⌊2 * b⌋₊ + 1) := fun m hm => by
      rw [Finset.mem_range]
      have := Nat.le_floor (Finset.mem_filter.mp hm).2
      omega
    have h8 := Finset.card_le_card h7
    rw [Finset.card_range] at h8
    have h9 : ((S' k).card : ℝ) ≤ ⌊2 * b⌋₊ + 1 := by exact_mod_cast h8
    have := Nat.floor_le (show 0 ≤ 2 * b by positivity)
    linarith
  let W : Finset ℕ := Finset.range (⌊2 * b⌋₊ + 1)
  have hWc : (W.card : ℝ) ≤ 6 * b := by
    simp only [W, Finset.card_range]; push_cast
    have := Nat.floor_le (show 0 ≤ 2 * b by positivity)
    linarith
  have hW2 : lev b W.card ≤ 2 := by
    have h0 : (0:ℝ) < W.card := by simp only [W, Finset.card_range]; positivity
    refine lev_le (by linarith) (by norm_num) ?_
    have h1 := log_le_log h0 hWc
    rw [log_mul (by norm_num) hb0.ne'] at h1
    have := log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)
    linarith
  let win (G : ℝ × ℝ) : Prop := |1 / G.1 - b| ≤ min ω 1 * b
  let 𝒜 (k : ℕ) : Set (ℝ × ℝ) := {G | G ∈ 𝒜₀ ∧ win G ∧ risk f n G.1 G.2 ≤ U + (k * e) * γ}
  let ℬ : Set (ℝ × ℝ) := {G | G ∈ 𝒜₀ ∧ win G}
  have hwin (G : ℝ × ℝ) (hG : G ∈ 𝒢) (h : win G) : |1 / G.1 - b| ≤ ω * b ∧ ⌊1 / G.1⌋₊ ≤ 2 * b ∧
      (⌊1 / G.1⌋₊ : ℝ) ≤ 1 / G.1 ∧ 1 / G.1 < ⌊1 / G.1⌋₊ + 1 := by
    have h0 : 0 < G.1 := (fits_of_mem h𝒢 hG).1
    have a1 := Nat.floor_le (show 0 ≤ 1 / G.1 by positivity)
    have a2 : min ω 1 * b ≤ 1 * b := by gcongr; exact min_le_right _ _
    have a3 : min ω 1 * b ≤ ω * b := by gcongr; exact min_le_left _ _
    have a4 := (abs_le.mp h).2
    exact ⟨h.trans a3, by linarith, a1, Nat.lt_floor_add_one _⟩
  let E (S : Finset ℕ) (𝒜 : Set (ℝ × ℝ)) : Set (Fin n → ℝ) := {X | ∃ G ∈ 𝒜,
    (lev b S.card + η) * γ + ξ X < risk f n G.1 G.2 - loss f G.1 G.2 X}
  have hE (k : ℕ) : sampleLaw f n (E (S' k) (𝒜 k)) ≤ ENNReal.ofReal η := by
    refine h2 _ (hS'c k) _ (fun G hG => hG.1) fun G hG => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hwin G (hsub hG.1) hG.2.1
    exact ⟨a1, _, Finset.mem_filter.mpr ⟨(hS k _).mpr ⟨G, hsub hG.1, a3, a4, hG.2.2⟩, a2⟩, a3, a4⟩
  have hEW : sampleLaw f n (E W ℬ) ≤ ENNReal.ofReal η := by
    refine h2 _ hWc _ (fun G hG => hG.1) fun G hG => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hwin G (hsub hG.1) hG.2
    exact ⟨a1, _, Finset.mem_range.mpr (by have := Nat.le_floor a2; omega), a3, a4⟩
  have hSl {k : ℕ} {G : ℝ × ℝ} (hG : G ∈ 𝒜 k) : lev b (S' k).card ≤ Φ + k * e := by
    have h0 : (0:ℝ) ≤ k * e := by positivity
    have h8 := h3 (k * e) h0
    have h9 : lev b (S' k).card ≤ lev b (lineLevel 𝒢 f f' n (k * e)) := by
      rw [← hSc]
      obtain ⟨a1, a2, a3, a4⟩ := hwin G (hsub hG.1) hG.2.1
      refine lev_mono (log_pos hb1) ?_ (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
      exact_mod_cast Finset.card_pos.mpr
        ⟨_, Finset.mem_filter.mpr ⟨(hS k _).mpr ⟨G, hsub hG.1, a3, a4, hG.2.2⟩, a2⟩⟩
    linarith
  have hevent : {X : Fin n → ℝ | ∃ G ∈ 𝒜₀, (Φ + ε) * γ + ξ X < U - loss f G.1 G.2 X} ⊆
      ({X | ∃ G ∈ 𝒢, min ω 1 * b < |1 / G.1 - b| ∧ loss f G.1 G.2 X < U} ∪ E W ℬ) ∪
        ⋃ k ∈ Finset.range (K + 1), E (S' k) (𝒜 k) := by
    rintro X ⟨G, hG, hX⟩
    by_contra hc'
    simp only [mem_union, not_or, mem_iUnion, not_exists] at hc'
    obtain ⟨⟨a1, a2⟩, a3⟩ := hc'
    have hξ := x2 X
    have a6 : 0 ≤ (Φ + ε) * γ := by positivity
    by_cases hmw : win G
    · set r := risk f n G.1 G.2
      set x := (r - U) / γ
      have hx0 : 0 ≤ x := div_nonneg (by linarith [hUr G (hsub hG)]) hγ.le
      have hx : r = U + x * γ := by simp only [x]; field_simp; ring
      rcases le_or_gt x (K * e) with hxK | hxK
      · set k := ⌈x / e⌉₊
        have hk : k ≤ K := Nat.ceil_le.mpr (by rwa [div_le_iff₀ he])
        have hk1 : x ≤ k * e := by
          have := Nat.le_ceil (x / e); rwa [div_le_iff₀ he] at this
        have hk2 : k * e < x + e := by
          have := Nat.ceil_lt_add_one (show 0 ≤ x / e by positivity)
          calc _ < (x / e + 1) * e := by gcongr
            _ = _ := by field_simp
        have hmS : G ∈ 𝒜 k := ⟨hG, hmw, by
          change r ≤ _; rw [hx]; gcongr⟩
        have a4 : r - loss f G.1 G.2 X ≤ (lev b (S' k).card + η) * γ + ξ X := by
          by_contra h
          exact a3 k (Finset.mem_range.mpr (by omega)) ⟨G, hmS, not_le.mp h⟩
        have a5 : (lev b (S' k).card + η) * γ ≤ (Φ + x + ε) * γ :=
          mul_le_mul_of_nonneg_right (by linarith [hSl hmS]) hγ.le
        nlinarith
      · have a4 : r - loss f G.1 G.2 X ≤ (lev b W.card + η) * γ + ξ X := by
          by_contra h
          exact a2 ⟨G, ⟨hG, hmw⟩, not_le.mp h⟩
        have a5 : (lev b W.card + η) * γ ≤ x * γ :=
          mul_le_mul_of_nonneg_right (by linarith) hγ.le
        linarith
    · exact a1 ⟨G, hsub hG, not_le.mp hmw, by linarith⟩
  have hsum : sampleLaw f n (⋃ k ∈ Finset.range (K + 1), E (S' k) (𝒜 k)) ≤
      ENNReal.ofReal ((K + 1) * η) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => hE k).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq ?_
    congr 1
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  refine (measure_mono hevent).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hfar hEW)) hsum).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem value_upper (H : NearUpper 𝒢 f f') : ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∃ K > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∃ ξ : (Fin n → ℝ) → ℝ, Integrable ξ (sampleLaw f n) ∧ (∀ X, 0 ≤ ξ X) ∧
    ∫ X, ξ X ∂sampleLaw f n ≤ ε * lineScale f f' n ∧
    sampleLaw f n {X | ∃ G ∈ 𝒢, C * lineScale f f' n + ξ X < bestRisk 𝒢 f n - loss f G.1 G.2 X} ≤
      ENNReal.ofReal (K / n) ∧
    sampleLaw f n {X | ∃ G ∈ 𝒢, (lineValue 𝒢 f f' n + ε) * lineScale f f' n + ξ X <
      bestRisk 𝒢 f n - loss f G.1 G.2 X} ≤ ENNReal.ofReal ε := by
  exact value_upper_subset hΩ hf h𝒢 (Subset.refl _) H

end LineH1
end OracleCount.RegularSecond
