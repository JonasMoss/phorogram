module

public import TautString.Modulus
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

/-! # The maximal function on the line

`maxFn h x` is the supremum of the means of h over the open intervals with rational ends that
contain x. `mean_le_maxFn`: twice this bounds the mean over every interval that contains x.
`maxFn_sq`: ∫ (maxFn h)² ≤ 32 ∫ h². -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope

variable {h : ℝ → ℝ≥0∞} {x u v : ℝ} {l : ℝ≥0∞}

/-- The maximal function. -/
def maxFn (h : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ p : ℚ × ℚ, (Ioo (p.1:ℝ) p.2).indicator
    (fun _ => (∫⁻ t in Ioo (p.1:ℝ) p.2, h t) / ENNReal.ofReal (p.2 - p.1)) x

theorem maxFn_measurable (h : ℝ → ℝ≥0∞) : Measurable (maxFn h) :=
  Measurable.iSup fun _ => measurable_const.indicator measurableSet_Ioo

theorem int_le_maxFn {p q : ℚ} (hx : x ∈ Ioo (p:ℝ) q) :
    ∫⁻ t in Ioo (p:ℝ) q, h t ≤ maxFn h x * ENNReal.ofReal (q - p) := by
  have h0 : 0 < (q:ℝ) - p := by linarith [hx.1, hx.2]
  have := le_iSup (fun p : ℚ × ℚ => (Ioo (p.1:ℝ) p.2).indicator
    (fun _ => (∫⁻ t in Ioo (p.1:ℝ) p.2, h t) / ENNReal.ofReal (p.2 - p.1)) x) (p, q)
  simp only [indicator_of_mem hx] at this
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top).mp this

/-- The integral over an interval around x. -/
theorem mean_le_maxFn (huv : u < v) (hx : x ∈ Icc u v) :
    ∫⁻ t in Icc u v, h t ≤ 2 * maxFn h x * ENNReal.ofReal (v - u) := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show u - (v-u)/2 < u by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v < v + (v-u)/2 by linarith)
  calc ∫⁻ t in Icc u v, h t ≤ ∫⁻ t in Ioo (p:ℝ) q, h t :=
        lintegral_mono_set fun t ht => ⟨hp2.trans_le ht.1, ht.2.trans_lt hq1⟩
    _ ≤ maxFn h x * ENNReal.ofReal (q - p) :=
        int_le_maxFn ⟨hp2.trans_le hx.1, hx.2.trans_lt hq1⟩
    _ ≤ maxFn h x * ENNReal.ofReal (2 * (v-u)) := by gcongr; linarith
    _ = _ := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring

/-- **The weak bound.** -/
theorem maxFn_weak (hi : ∫⁻ t, h t ≠ ∞) (hl0 : l ≠ 0) (hl : l ≠ ∞) :
    volume {x | l < maxFn h x} ≤ 4 * (∫⁻ t, h t) / l := by
  let T : Set (ℚ × ℚ) := {p | p.1 < p.2 ∧
    l * ENNReal.ofReal (p.2 - p.1) < ∫⁻ t in Ioo (p.1:ℝ) p.2, h t}
  let c (p : ℚ × ℚ) : ℝ := ((p.1:ℝ) + p.2) / 2
  let r (p : ℚ × ℚ) : ℝ := ((p.2:ℝ) - p.1) / 2
  have hb (p : ℚ × ℚ) : ball (c p) (r p) = Ioo (p.1:ℝ) p.2 := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> simp only [c, r] <;> ring
  have hR : ∀ p ∈ T, r p ≤ ((∫⁻ t, h t) / l).toReal := fun p hp => by
    have h1 : ENNReal.ofReal (p.2 - p.1) ≤ (∫⁻ t, h t) / l := by
      rw [ENNReal.le_div_iff_mul_le (.inl hl0) (.inl hl), mul_comm]
      exact hp.2.le.trans (setLIntegral_le_lintegral _ _)
    have h2 := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top hi hl0)).mp h1
    have h3 : (p.1:ℝ) < p.2 := by exact_mod_cast hp.1
    simp only [r]; linarith
  obtain ⟨U, hUT, hd, hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T c r _ hR 4 (by norm_num)
  have hU : U.Countable := U.to_countable
  have h1 : {x | l < maxFn h x} ⊆ ⋃ p ∈ U, ball (c p) (4 * r p) := by
    intro x hx
    obtain ⟨p, hp⟩ := lt_iSup_iff.mp (show l < maxFn h x from hx)
    by_cases hxp : x ∈ Ioo (p.1:ℝ) p.2
    · rw [indicator_of_mem hxp] at hp
      have h3 : (p.1:ℝ) < p.2 := hxp.1.trans hxp.2
      have hpT : p ∈ T := ⟨by exact_mod_cast h3, by
        rwa [ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.mpr (by linarith)).ne')
          (.inl ENNReal.ofReal_ne_top)] at hp⟩
      obtain ⟨b, hb1, hb2⟩ := hc p hpT
      exact mem_iUnion₂.mpr ⟨b, hb1, hb2 (by rw [hb]; exact hxp)⟩
    · rw [indicator_of_notMem hxp] at hp; exact (not_lt_zero hp).elim
  have h2 : l * volume (⋃ p ∈ U, ball (c p) (4 * r p)) ≤ 4 * ∫⁻ t, h t := by
    calc l * volume (⋃ p ∈ U, ball (c p) (4 * r p))
        ≤ l * ∑' p : U, volume (ball (c p) (4 * r p)) := by
          gcongr; exact measure_biUnion_le _ hU _
      _ = ∑' p : U, 4 * (l * ENNReal.ofReal ((p:ℚ×ℚ).2 - (p:ℚ×ℚ).1)) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext p
          rw [Real.volume_ball, show 2 * (4 * r p) = 4 * (((p:ℚ×ℚ).2:ℝ) - (p:ℚ×ℚ).1) by
            simp only [r]; ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
      _ ≤ ∑' p : U, 4 * ∫⁻ t in ball (c p) (r p), h t := by
          gcongr with p
          rw [hb]; exact (hUT p.2).2.le
      _ = 4 * ∫⁻ t in ⋃ p ∈ U, ball (c p) (r p), h t := by
          rw [ENNReal.tsum_mul_left, lintegral_biUnion hU (fun _ _ => measurableSet_ball) hd]
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  rw [ENNReal.le_div_iff_mul_le (.inl hl0) (.inl hl), mul_comm]
  exact (mul_le_mul_right (measure_mono h1) l).trans h2

theorem maxFn_split :
    maxFn h x ≤ maxFn ({t | l < h t}.indicator h) x + l := by
  refine iSup_le fun p => ?_
  by_cases hx : x ∈ Ioo (p.1:ℝ) p.2
  · rw [indicator_of_mem hx]
    have h0 : 0 < (p.2:ℝ) - p.1 := by linarith [hx.1, hx.2]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ t in Ioo (p.1:ℝ) p.2, h t
        ≤ ∫⁻ t in Ioo (p.1:ℝ) p.2, ({t | l < h t}.indicator h t + l) := by
          refine lintegral_mono fun t => ?_
          by_cases ht : l < h t
          · rw [indicator_of_mem (show t ∈ {t | l < h t} from ht)]; exact le_self_add
          · rw [indicator_of_notMem (show t ∉ {t | l < h t} from ht), zero_add]; exact not_lt.mp ht
      _ = (∫⁻ t in Ioo (p.1:ℝ) p.2, {t | l < h t}.indicator h t) + l * ENNReal.ofReal (p.2-p.1) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo]
      _ ≤ _ := by rw [add_mul]; gcongr; exact int_le_maxFn hx
  · rw [indicator_of_notMem hx]; exact zero_le

/-- **The strong bound.** -/
theorem maxFn_sq {g : ℝ → ℝ} (hm : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hi : Integrable g) :
    ∫⁻ x, maxFn (fun t => ENNReal.ofReal (g t)) x ^ 2 ≤ 32 * ∫⁻ x, ENNReal.ofReal (g x) ^ 2 := by
  set h : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (g t)
  have hh : Measurable h := hm.ennreal_ofReal
  have hfin : ∫⁻ t, h t ≠ ∞ := hi.lintegral_lt_top.ne
  have hae : ∀ᵐ x, maxFn h x < ∞ := by
    rw [ae_iff]
    have key (k : ℕ) (hk : 0 < k) : volume {x | ¬ maxFn h x < ∞} ≤ 4 * (∫⁻ t, h t) / k :=
      (measure_mono (by
        intro x hx
        have hx' : maxFn h x = ∞ := by simpa using hx
        change (k:ℝ≥0∞) < maxFn h x
        rw [hx']; exact ENNReal.natCast_lt_top k)).trans
        (maxFn_weak hfin (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k))
    refine le_antisymm (ge_of_tendsto (f := fun k : ℕ => 4 * (∫⁻ t, h t) / k) ?_
      ((eventually_gt_atTop 0).mono key)) zero_le
    exact ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
      (.inr (ENNReal.mul_ne_top (by norm_num) hfin)) |>.trans_eq (by simp)
  let G (x : ℝ) : ℝ := (maxFn h x).toReal / 2
  have hG : Measurable G := (maxFn_measurable h).ennreal_toReal.div_const 2
  have hG0 (x) : 0 ≤ G x := by positivity
  have e1 : ∫⁻ x, maxFn h x ^ 2 = 4 * ∫⁻ x, ENNReal.ofReal (∫ t in (0:ℝ)..G x, 2*t) := by
    have e0 (x : ℝ) : ∫ t in (0:ℝ)..G x, 2*t = G x ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    simp only [e0]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae (hae.mono fun x hx => ?_)
    beta_reduce
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
      show (4:ℝ) * G x ^ 2 = (maxFn h x).toReal ^ 2 by simp only [G]; ring,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  rw [e1, lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t => 2*t) volume (ae_of_all _ hG0) hG.aemeasurable
    (fun t _ => (by fun_prop : Continuous fun t : ℝ => 2*t).intervalIntegrable _ _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by positivity)]
  let μ : Measure ℝ := volume.withDensity h
  have e2 : ∫⁻ x, h x ^ 2 = ∫⁻ t in Ioi (0:ℝ), μ {x | t < g x} := by
    rw [← lintegral_eq_lintegral_meas_lt μ (ae_of_all _ h0) hm.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hh hh]
    exact lintegral_congr fun x => sq _
  rw [e2, show (32:ℝ≥0∞) = 4 * 8 by norm_num, mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have ht' : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hs : {x | t < g x} = {x | ENNReal.ofReal t < h x} := by
    ext x; simp only [mem_ofPred_eq, h]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
  have hsm : MeasurableSet {x | t < g x} := measurableSet_lt measurable_const hm
  have h3 : ∫⁻ x, {x | ENNReal.ofReal t < h x}.indicator h x = μ {x | t < g x} := by
    rw [← hs, lintegral_indicator hsm, withDensity_apply _ hsm]
  have h4 : volume {x | t < G x} ≤ 4 * μ {x | t < g x} / ENNReal.ofReal t := by
    rw [← h3]
    refine le_trans (measure_mono_ae ?_) (maxFn_weak (h := {x | ENNReal.ofReal t < h x}.indicator h)
      ?_ ht' ENNReal.ofReal_ne_top)
    · filter_upwards [hae] with x hx (h5 : t < G x)
      have h6 : ENNReal.ofReal t + ENNReal.ofReal t < maxFn h x := by
        rw [← ENNReal.ofReal_add ht.le ht.le, ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hx.ne]
        simp only [G] at h5; linarith
      exact lt_of_add_lt_add_right (h6.trans_le maxFn_split)
    · exact ne_top_of_le_ne_top hfin (lintegral_mono fun x => indicator_le_self _ _ x)
  calc volume {x | t < G x} * ENNReal.ofReal (2*t)
      ≤ (4 * μ {x | t < g x} / ENNReal.ofReal t) * ENNReal.ofReal (2*t) := by gcongr
    _ = 8 * μ {x | t < g x} := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_left_comm,
          ENNReal.div_mul_cancel ht' ENNReal.ofReal_ne_top]
        ring

end OracleCount.StringSlope
