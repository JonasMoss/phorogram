module

public import PseudoRegular.BrownianOscillation
import Mathlib.Tactic

/-! # Brownian paths take both signs near every visit to a fixed level -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
local notation "I" => unitInterval

theorem brownian_final_ne (h : IsBrownianReal W P) (c : ℝ) :
    ∀ᵐ ω ∂P, windowMk h 0 1 ω 1 ≠ c := by
  have hn : P.map (fun ω => windowMk h 0 1 ω 1) {c} = 0 := by
    rw [window_endpoint h le_rfl zero_le_one,Real.toNNReal_one]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton c)
  have hm : Measurable (fun ω => windowMk h 0 1 ω 1) :=
    (ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)
  rw [Measure.map_apply hm (measurableSet_singleton c)] at hn
  exact ae_iff.mpr (by simpa using! hn)

private theorem brownian_near_sign (h : IsBrownianReal W P) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t : I, windowMk h 0 1 ω t = c → ∀ ε : ℝ, 0 < ε →
      ∃ u : I, |u.val - t.val| < ε ∧ s * (windowMk h 0 1 ω u - c) < 0 := by
  have hh := ae_all_iff.mpr fun r : {r : ℚ × ℚ // 0 < (r.1:ℝ) ∧ (r.1:ℝ) < (r.2:ℝ)} =>
    brownian_interval_sign h c hs r.property.1 (sub_pos.mpr r.property.2)
  have hi := ae_all_iff.mpr fun r : {r : ℚ // 0 < (r:ℝ)} =>
    brownian_initial_sign h hs r.property
  have hm := ae_all_iff.mpr fun r : ℚ => windowMk_ae h 0 r
  filter_upwards [hh,hi,hm,brownian_final_ne h c,windowMk_ae h 0 1,h.eval_zero_ae_eq_zero]
    with ω hrect hinit hwm h1 hw h0 t ht ε hε
  have hpath (u : I) : windowMk h 0 1 ω u = W u.val.toNNReal ω := by
    simp [hw,h0]
  have ht1 : t.val < 1 := t.property.2.lt_of_ne (fun he =>
    h1 (by rwa [← (show t = 1 from Subtype.ext he)]))
  rw [hpath] at ht
  rcases t.property.1.eq_or_lt with he|hp
  · have hc : c = 0 := by simpa [← he,h0] using ht.symm
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min hε zero_lt_one)
    obtain ⟨u,hu⟩ := hinit ⟨r,hr⟩
    have hnn := mul_nonneg hr.le u.property.1
    have hle := mul_le_of_le_one_right hr.le u.property.2
    let v : I := ⟨(r:ℝ)*u.val,hnn,hle.trans (lt_min_iff.mp hr').2.le⟩
    refine ⟨v,?_,?_⟩
    · rw [← he,sub_zero,abs_of_nonneg hnn]
      exact hle.trans_lt (lt_min_iff.mp hr').1
    rw [hpath,hc,sub_zero]
    simpa [hwm,h0] using! hu
  obtain ⟨a,ha,hat⟩ := exists_rat_btwn (max_lt hp (sub_lt_self t.val hε))
  obtain ⟨b,htb,hb⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right t.val hε))
  obtain ⟨ha0,haε⟩ := max_lt_iff.mp ha
  obtain ⟨hb1,hbε⟩ := lt_min_iff.mp hb
  have hit := hrect ⟨(a,b),ha0,hat.trans htb⟩
  simp only [add_sub_cancel] at hit
  obtain ⟨v,hv,hv'⟩ := hit t.val ⟨hat.le,htb.le⟩ ht
  let u : I := ⟨v,ha0.le.trans hv.1,hv.2.trans hb1.le⟩
  refine ⟨u,?_,by rw [hpath]; exact hv'⟩
  change |v-t.val| < ε
  rw [abs_lt]
  constructor <;> linarith [hv.1,hv.2]

/-- Almost surely, a fixed level is missed at the final time, and every
visit has paths on both sides of the level arbitrarily nearby. This
includes a visit at time zero when the initial height is the level. -/
theorem brownian_crossing (h : IsBrownianReal W P) (b : ℝ) :
    ∀ᵐ ω ∂P, windowMk h 0 1 ω 1 ≠ b ∧
      ∀ t : I, windowMk h 0 1 ω t = b → ∀ ε : ℝ, 0 < ε →
        (∃ u : I, |u.val - t.val| < ε ∧ windowMk h 0 1 ω u < b) ∧
        ∃ v : I, |v.val - t.val| < ε ∧ b < windowMk h 0 1 ω v := by
  filter_upwards [brownian_final_ne h b,brownian_near_sign h b one_ne_zero,
    brownian_near_sign h b (neg_ne_zero.mpr one_ne_zero)] with ω h1 hp hn
  refine ⟨h1,fun t ht ε hε => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hp t ht ε hε
  obtain ⟨v,hv,hv'⟩ := hn t ht ε hε
  exact ⟨⟨u,hu,by linarith⟩,v,hv,by linarith⟩

end OracleCount.PseudoRegular
