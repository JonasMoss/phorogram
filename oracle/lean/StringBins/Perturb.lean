import StringBins.Resample
import Mathlib.Tactic

/-! # The slope of the majorant when the path is moved by a ramp

Subtract ε times the ramp min(t⁺,h) from the path. The slope at 0 falls by at most ε min(b,h)/(b-a),
where b is the right end of the old bin and a the left end of the new one (`slope_move`). As ε → 0 the
left end does not move to the right of the old one (`lft_move`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare
open OracleCount.Penalised.Local (Path)

variable {a b c ε h t x : ℝ} {w : Path}

theorem ramp_neg (hh : 0 ≤ h) (ht : t ≤ 0) : ramp 0 h t = 0 := by
  rw [ramp_apply, sub_zero, abs_of_nonpos ht, abs_of_nonpos (by linarith : t - h ≤ 0),
    abs_of_nonneg hh, abs_zero]; ring

theorem ramp_pos (hh : 0 ≤ h) (ht : 0 ≤ t) : ramp 0 h t = min t h := by
  rw [ramp_apply, sub_zero, abs_of_nonneg ht, abs_of_nonneg hh, abs_zero]
  rcases le_total t h with h1 | h1
  · rw [min_eq_left h1, abs_of_nonpos (by linarith : t - h ≤ 0)]; ring
  · rw [min_eq_right h1, abs_of_nonneg (by linarith : 0 ≤ t - h)]; ring

theorem ramp_mem (hh : 0 ≤ h) (t : ℝ) : 0 ≤ ramp 0 h t ∧ ramp 0 h t ≤ h := by
  rcases le_total t 0 with ht | ht
  · rw [ramp_neg hh ht]; exact ⟨le_rfl, hh⟩
  · rw [ramp_pos hh ht]; exact ⟨le_min ht hh, min_le_right _ _⟩

/-- The path minus ε times the ramp. -/
def down (h ε : ℝ) (w : Path) : Path := w + (-ε) • ramp 0 h

theorem down_apply (h ε : ℝ) (w : Path) (t : ℝ) : down h ε w t = w t - ε * ramp 0 h t := by
  change w t + -ε * ramp 0 h t = _; ring

theorem V_down (h ε : ℝ) (w : Path) (t : ℝ) : V (down h ε w) t = V w t - ε * ramp 0 h t := by
  unfold V; rw [down_apply]; ring

theorem down_tame (hh : 0 ≤ h) (hε : 0 ≤ ε) (hw : StringShare.Tame w) : StringShare.Tame (down h ε w) := by
  obtain ⟨C, hC, h1⟩ := hw
  refine ⟨C, hC, fun t => ?_⟩
  rw [down_apply]
  have := mul_nonneg hε (ramp_mem hh t).1
  linarith [h1 t]

/-- **The slope falls by at most ε min(b,h)/(b-a).** -/
theorem slope_move (hh : 0 ≤ h) (hε : 0 ≤ ε) (hw : StringShare.Tame w) (h0 : ¬ Touch w 0)
    (h0' : ¬ Touch (down h ε w) 0) : 0 ≤ StringShare.slope w 0 - StringShare.slope (down h ε w) 0 ∧
      StringShare.slope w 0 - StringShare.slope (down h ε w) 0 ≤ ε * (min (rgt w 0) h/(rgt w 0 - lft (down h ε w) 0)) := by
  have hw' := down_tame hh hε hw
  obtain ⟨a1, a2, a3, a4, -⟩ := line_above hw h0
  obtain ⟨b1, b2, b3, b4, -⟩ := line_above hw' h0'
  constructor
  · have h1 := a3 (rgt (down h ε w) 0)
    have h2 := b4 (lft w 0)
    rw [V_down, V_down, ramp_neg hh a1.le] at h2
    have h3 := mul_nonneg hε (ramp_mem hh (rgt (down h ε w) 0)).1
    have h4 : 0 < rgt (down h ε w) 0 - lft w 0 := by linarith
    by_contra hn
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) h4]
  · have h1 := a4 (lft (down h ε w) 0)
    have h2 := b3 (rgt w 0)
    rw [V_down, V_down, ramp_neg hh b1.le, ramp_pos hh a2.le] at h2
    have h4 : 0 < rgt w 0 - lft (down h ε w) 0 := by linarith
    rw [← mul_div_assoc, le_div_iff₀ h4]
    linarith

theorem ratio_mem {b h a : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (ha : a ≤ 0) :
    0 ≤ min b h/(b-a) ∧ min b h/(b-a) ≤ 1 := by
  have h1 : 0 < b - a := by linarith
  exact ⟨div_nonneg (le_min hb.le hh) h1.le, (div_le_one h1).2 ((min_le_left _ _).trans (by linarith))⟩

/-- **The new left end is not much to the right of the old one.** -/
theorem lft_move (hh : 0 ≤ h) {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (hl : Tendsto e atTop (𝓝 0))
    (hw : StringShare.Tame w) (h0 : ¬ Touch w 0) (hn : ∀ n, ¬ Touch (down h (e n) w) 0) :
    Tendsto (fun n => max (lft (down h (e n) w) 0) (lft w 0)) atTop (𝓝 (lft w 0)) := by
  obtain ⟨a1, a2, -⟩ := line_above hw h0
  have hs : Tendsto (fun n => StringShare.slope (down h (e n) w) 0) atTop (𝓝 (StringShare.slope w 0)) := by
    have h1 (n) := slope_move hh (he n) hw h0 (hn n)
    have h2 (n) := (ratio_mem a2 hh (line_above (down_tame hh (he n) hw) (hn n)).1.le).2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => StringShare.slope w 0 - e n)
      (h := fun _ => StringShare.slope w 0) (by simpa using hl.const_sub (StringShare.slope w 0)) tendsto_const_nhds
      (fun n => ?_) (fun n => ?_)
    · have := mul_le_mul_of_nonneg_left (h2 n) (he n)
      have h3 := (h1 n).2
      beta_reduce; linarith
    · have := (h1 n).1
      beta_reduce; linarith
  refine tendsto_order.2 ⟨fun y hy => .of_forall fun n => hy.trans_le (le_max_right _ _), fun y hy => ?_⟩
  by_contra hc
  rw [not_eventually] at hc
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hc
  have hmem (n) : lft (down h (e (φ n)) w) 0 ∈ Icc y 0 := by
    have h1 := not_lt.1 (hφ' n)
    refine ⟨(le_max_iff.1 h1).resolve_right (not_le.2 hy), ?_⟩
    exact (line_above (down_tame hh (he _) hw) (hn _)).1.le
  obtain ⟨z, hz, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hsub : Tendsto (fun n => φ (ψ n)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have ht : Touch w z := by
    refine ⟨StringShare.slope w 0, fun s => ?_⟩
    have hz' : Tendsto (fun n => lft (down h (e (φ (ψ n))) w) 0) atTop (𝓝 z) := hlim
    have hs' := hs.comp hsub
    have he' := hl.comp hsub
    refine le_of_tendsto_of_tendsto' (b := atTop)
      (f := fun n => V w s - e (φ (ψ n)) * ramp 0 h s - StringShare.slope (down h (e (φ (ψ n))) w) 0 * s)
      (g := fun n => V w (lft (down h (e (φ (ψ n))) w) 0) -
        StringShare.slope (down h (e (φ (ψ n))) w) 0 * lft (down h (e (φ (ψ n))) w) 0) ?_ ?_ fun n => ?_
    · simpa using (tendsto_const_nhds.sub (he'.mul_const _)).sub (hs'.mul_const s)
    · exact (((V_cont w).tendsto z).comp hz').sub (hs'.mul hz')
    · have b := line_above (down_tame hh (he (φ (ψ n))) hw) (hn _)
      have h3 := b.2.2.1 s
      rw [V_down, V_down, ramp_neg hh b.1.le] at h3
      simpa using h3
  linarith [le_lft ht hz.2, hz.1]

/-! ### Null sets -/

theorem down_meas (h ε : ℝ) : Measurable (down h ε) := add_meas 0 h (-ε)

/-- The density of the moved path. -/
def dens (h ε : ℝ) (w : Path) : ℝ := Real.exp (-ε * inc 0 h w - ε^2*h/2)

theorem down_law (hh : 0 < h) (ε : ℝ) :
    motion.map (down h ε) = motion.withDensity fun w => ENNReal.ofReal (dens h ε w) := by
  ext s hs
  have h1 := shift_lint hh (-ε) (F := s.indicator 1) (measurable_one.indicator hs)
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, Measure.map_apply (down_meas h ε) hs,
    ← lintegral_indicator_one ((down_meas h ε) hs)]
  refine Eq.trans ?_ (h1.trans (lintegral_congr fun w => ?_))
  · rfl
  · by_cases h2 : w ∈ s
    · simp [h2, dens]
    · simp [h2]

theorem down_qmp (hh : 0 < h) (ε : ℝ) : QuasiMeasurePreserving (down h ε) motion motion :=
  ⟨(down_meas h ε).aemeasurable, by rw [down_law hh ε]; exact withDensity_absolutelyContinuous _ _⟩

theorem dens_meas (h ε : ℝ) : Measurable (dens h ε) :=
  (((inc_meas 0 h).const_mul (-ε)).sub_const _).exp

theorem down_integral (hh : 0 < h) (ε : ℝ) {f : Path → ℝ} (hf : AEMeasurable f motion) :
    ∫ w, f (down h ε w) ∂motion = ∫ w, dens h ε w * f w ∂motion := by
  have h1 : AEStronglyMeasurable f (motion.map (down h ε)) :=
    (hf.mono_ac (down_qmp hh ε).absolutelyContinuous).aestronglyMeasurable
  rw [← integral_map (down_meas h ε).aemeasurable h1, down_law hh ε,
    integral_withDensity_eq_integral_toReal_smul (dens_meas h ε).ennreal_ofReal (by simp)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0 ≤ dens h ε w from (Real.exp_pos _).le)]

theorem down_integrable (hh : 0 < h) (ε : ℝ) {f : Path → ℝ} (hf : AEMeasurable f motion)
    (hi : Integrable (fun w => dens h ε w * f w) motion) :
    Integrable (fun w => f (down h ε w)) motion := by
  have h1 : AEStronglyMeasurable f (motion.map (down h ε)) :=
    (hf.mono_ac (down_qmp hh ε).absolutelyContinuous).aestronglyMeasurable
  refine (integrable_map_measure h1 (down_meas h ε).aemeasurable).1 ?_
  rw [down_law hh ε, integrable_withDensity_iff_integrable_smul' (dens_meas h ε).ennreal_ofReal (by simp)]
  refine hi.congr (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0 ≤ dens h ε w from (Real.exp_pos _).le)]

end OracleCount.StringBins
