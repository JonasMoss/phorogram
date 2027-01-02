module

public import RegularSecond.Modulus.Level
public import RegularSecond.Modulus.Risk
public import RegularSecond.Formula.Value
public import RegularSecond.LineFormula.Value

/-! # Refined deterministic upper bound on the value of hindsight -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

open Formula
variable {f v : ℝ → ℝ} {α ε : ℝ} {Ω : Set ℝ} {𝒢 : Set (ℝ × ℝ)}

/-- Corollary (b) for the deterministic value on the unit interval. -/
theorem value_unit (hf : UnitH1 f v) (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : Shift (Icc (0:ℝ) 1) v α) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, formulaValue f v n ≤ √(4/3 * (1 - α/2)) + ε := by
  obtain ⟨W,hW,hR⟩ := approx_unit hf hα hu hs
  have hA : 0 < slopeEnergy v := hf.nonuniform
  have hL := (tendsto_bestCount hA).eventually
    (level hu hW (√(∫ x in (0:ℝ)..1, f x ^ 2)) he)
  filter_upwards [hL, scale_facts hf 2, level_le hf one_pos, level_window hf
    (show 0 < (2:ℕ) by norm_num)] with n hl ⟨hn,hb,hb₂,_,hγ,_⟩ htop hwin
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0,le_rfl⟩⟩
  refine ciSup_le fun ⟨t,ht⟩ => ?_
  change lev (bestCount v n) (levelCount f v n t) - t ≤ _
  rcases le_or_gt 2 t with h | h
  · exact (sub_nonpos.mpr ((htop _ ht).2 h)).trans (by positivity)
  obtain ⟨S,hS,hc⟩ := level_set hf hn t
  rw [← hc]
  refine (sub_le_self _ ht).trans (hl n hn S (unitRisk f n) ?_)
  intro i hi
  obtain ⟨hi₀,hM⟩ := (hS i).mp hi
  have hM' := hM.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.le hγ.le))
  have hw := (mem_win (by norm_num) (bestCount_pos hA hn)).mp (hwin i hi₀ hM')
  unfold Near at hw
  push_cast at hw
  have hw' : |(i:ℝ) - bestCount v n| ≤ bestCount v n / 2 := by linarith
  exact ⟨i,riskAt f n i,le_rfl,by linarith,hw',hR n hn hb₂ i hi₀ hw',
    unitRisk_le f n hi₀,hM'⟩

/-- Corollary (b) for the line, the half-line and anchored integers.
The upper bound on the deterministic value requires no log moment. -/
theorem value_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (h𝒢 : 𝒢 ∈ lineFamilies Ω) (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : Shift Ω v α) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, lineValue 𝒢 f v n ≤ √(4/3 * (1 - α/2)) + ε := by
  obtain ⟨W,hW,hR⟩ := approx_line hΩ hf hα hu hs
  have hL := (hf.count_tendsto hΩ).eventually (level hu hW (√(∫ x, f x ^ 2)) he)
  filter_upwards [hL, hf.scale_facts hΩ 2, hf.level_le hΩ h𝒢 one_pos,
    hf.level_window hΩ h𝒢 (show (0:ℝ) < 1/2 by norm_num) 2 zero_le_two]
    with n hl ⟨hn,_,hb₂,_,hγ⟩ htop hwin
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0,le_rfl⟩⟩
  refine ciSup_le fun ⟨t,ht⟩ => ?_
  change lev (lineCount v n) (lineLevel 𝒢 f v n t) - t ≤ _
  rcases le_or_gt 2 t with h | h
  · exact (sub_nonpos.mpr ((htop _ ht).2 h)).trans (by positivity)
  obtain ⟨S,hS,hc⟩ := hf.level_set hΩ h𝒢 hn t
  rw [← hc]
  refine (sub_le_self _ ht).trans (hl n hn S (bestRisk 𝒢 f n) ?_)
  intro i hi
  obtain ⟨G,hG,hi₁,hi₂,hM⟩ := (hS i).mp hi
  have hM' := hM.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.le hγ.le))
  have hfit := fits_of_mem h𝒢 hG
  have hw : |1/G.1 - lineCount v n| ≤ lineCount v n / 2 := by
    linarith [hwin G.1 G.2 hfit hM']
  exact ⟨1/G.1,risk f n G.1 G.2,hi₁,hi₂,hw,hR n hn hb₂ G.1 G.2 hfit hw,
    bestRisk_le f n hG,hM'⟩

end OracleCount.RegularSecond.Modulus
