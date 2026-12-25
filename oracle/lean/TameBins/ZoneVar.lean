module

public import TameBins.ZoneMapMain
public import TameBins.ZoneMapLaw
import CountClt.PiecesUniform
import Mathlib.Tactic

/-!
# The variance of the count of one zone

`zoneVariance`: by `zoneMap` the count of a zone is the count of a window of a density of one class,
with the same law. For the class `window_variance_unif` has the bound with one constant.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace TameBins.Zone
open OracleCount (Batch poissonSample H1Density densLaw)
open OracleCount.CLT

/-- **The variance of the count of one zone.** -/
theorem zoneVariance : ZoneVariance := by
  obtain ⟨lo, hi, Λ, κ, c, C, K₀, hlo, hhi, hκ, hΛ, hc, hmap⟩ := zoneMap
  obtain ⟨d, V, hd, hV, hvar⟩ := window_variance_unif (S := Λ) hlo hhi hκ hΛ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hvar
  refine ⟨V / lo + 1, max (max K₀ (d / c)) ((N : ℝ) ^ (1 / 3 : ℝ) / c), by positivity,
    fun f φ s a b n hf hn h hK win hw => ?_⟩
  obtain ⟨hK, hK2⟩ := max_le_iff.1 hK
  obtain ⟨hK, hK1⟩ := max_le_iff.1 hK
  obtain ⟨g, n', t, σ, hB, hg, hd1, hk, hn', hσ, h0, h1, he, e1, -, e3⟩ :=
    hmap f φ s a b n hn h hK
  have P : Map.Part f g n n' t σ a b := ⟨hn, hn', hσ, h.lt, h0, h1, he⟩
  have := hf.prob
  have := hd1.prob
  have hab' := zoom_mono (t := t) hσ h.lt
  have m1 := hw.measurable hg hn' hab'
  have m2 := m1.mono (countField_le _) le_rfl
  have m3 := Normal.zoom_field hσ t a b m1
  have m4 := m3.mono (countField_le _) le_rfl
  have hlaw := P.law hf hd1 m1
  have hmem := hw.memLp (n := n') hg hn' hab'
  rw [P.win hw]
  have hid : MemLp id 2 ((poissonSample (densLaw g) n').map
      (win g n' (t + σ * a) (t + σ * b))) :=
    (memLp_map_measure_iff (by fun_prop) m2.aemeasurable).2 hmem
  refine ⟨m3, (memLp_map_measure_iff (by fun_prop) m4.aemeasurable).1 (hlaw ▸ hid), ?_⟩
  rw [← variance_id_map m4.aemeasurable, hlaw, variance_id_map m2.aemeasurable]
  -- the size of `n'` and the length of the image
  have hU := unit_pos hn h.pos h.slope_pos
  have hT : 0 ≤ (n' : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hNn : N ≤ n' := by
    have k1 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n' : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hc] at hK2; linarith
    exact_mod_cast (Real.rpow_le_rpow_iff N.cast_nonneg n'.cast_nonneg (by norm_num)).1 k1
  have hlen : (n' : ℝ) ^ (1 / 3 : ℝ) * (t + σ * b - (t + σ * a)) =
      units n φ s a b * (σ * unit n φ s * (n' : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [units]; field_simp; ring
  have hKpos : 0 ≤ units n φ s a b := div_nonneg (sub_pos.2 h.lt).le hU.le
  refine (hN n' hNn g hB hg hd1 hk _ _ h0 h1 ?_ win hw).trans ?_
  · rw [hlen]
    rw [div_le_iff₀ hc] at hK1
    exact hK1.trans (mul_le_mul_of_nonneg_left e1 hKpos)
  -- the mass
  have hm := P.mass le_rfl h.lt.le le_rfl
  have k1 := (hB.mass hg h0 hab'.le h1).1
  have k2 : ∫ x in a..b, f x ≤ (law f).real (Icc a b) := by
    rw [← Normal.law_mass hf h.lt.le]; exact measureReal_mono Ico_subset_Icc_self
  have k3 : 0 ≤ (law f).real (Icc a b) := measureReal_nonneg
  have k4 : lo * ((t + σ * b - (t + σ * a)) * n') ≤ (law f).real (Icc a b) * n := by
    calc _ = n' * (lo * (t + σ * b - (t + σ * a))) := by ring
      _ ≤ n' * ∫ y in (t + σ * a)..(t + σ * b), g y := by gcongr
      _ = n * ∫ x in a..b, f x := hm.symm
      _ ≤ n * (law f).real (Icc a b) := by gcongr
      _ = _ := mul_comm _ _
  calc _ = V / lo * (lo * ((t + σ * b - (t + σ * a)) * n')) := by field_simp
    _ ≤ V / lo * ((law f).real (Icc a b) * n) := by gcongr
    _ ≤ (V / lo + 1) * ((law f).real (Icc a b) * n) := by
      gcongr; linarith
    _ = _ := by ring

end TameBins.Zone
