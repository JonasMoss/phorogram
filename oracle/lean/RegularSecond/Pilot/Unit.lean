module
public import RegularSecond.Pilot.Transfer
public import RegularSecond.Formula.Main
public import RegularSecond.Formula.Localize
public import RegularSecond.Noise.Main

/-! # Hindsight attainment by H¹ pilots on the unit interval -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot

variable {f v : ℝ → ℝ} {g : Family}

private theorem unit_weak (hf : UnitH1 f v) : WeakDensity f := by
  obtain ⟨F,_,hb⟩ := hf.bounded
  exact ⟨hf.nonneg,hf.integrable,hf.mass_one,hf.memLp,hf.measurable,
    fun _ _ => ⟨F,by rintro _ ⟨x,_,rfl⟩; exact hb x⟩⟩

theorem unit_tracks (hf : UnitH1 f v) :
    Tracks f (unitRisk f) (unitScale f v) (formulaValue f v) :=
  tracks_of_mean (unit_weak hf) (formula_unit _ _ hf).1 (Formula.value_tendsto hf)

theorem unit_localizes (hf : UnitH1 f v) : Localizes f v := by
  obtain ⟨c,hc,C,_,ht⟩ := Formula.loss_gap hf (1/2) (by norm_num)
  have hL : Likely f fun n X => Inside X ∧ ∀ m : ℕ, 0 < m →
      1/2 * bestCount v n < |(m:ℝ) - bestCount v n| →
      unitRisk f n + c * ((m + bestCount v n) / n) ≤ lossAt f m X := by
    refine likely_of_bounds fun ε hε => ?_
    have hC : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [ht,hC.eventually_le_const hε] with n hn h
    exact hn.trans (ENNReal.ofReal_le_ofReal h)
  refine ⟨c/4,by positivity,(hL.and (unit_tracks hf 1 one_pos)).mono ?_⟩
  filter_upwards [Formula.value_facts hf one_pos,Formula.scale_small hf
    (show 0 < c/4 by positivity),unitScale_pos hf,eventually_gt_atTop 0]
      with n hv hs hγ hn X hx m hm hl
  have h1 := (abs_le.mp hx.2).1
  rw [le_sub_iff_add_le,le_div_iff₀ hγ] at h1
  by_contra hfar
  have h2 := hx.1.2 m hm (by unfold CloseTo at hfar; linarith)
  rw [add_div] at h2
  have hm' : 0 < c * ((m:ℝ)/n) := by positivity
  have hc' : 0 < c * (bestCount v n/n) := mul_pos hc
    (div_pos (bestCount_pos (f' := v) hf.nonuniform hn) (by positivity))
  linarith [mul_nonneg hv.2.2.1 hγ.le]

/-- Every pilot minimizer matches unrestricted hindsight up to oₚ(γₙ).
No extra smoothness hypothesis is required for this conclusion. -/
theorem unit_regret (hf : UnitH1 f v) (hg : Accurate (Icc 0 1) f v g) :
    SmallRegret f (unitScale f v) g := by
  obtain ⟨F,hF,hb⟩ := hf.bounded
  exact small_regret (.inl rfl) (unit_weak hf) (unit_sobolev hf)
    (zero_lt_one.trans_le hF) hb (u := v) hf.nonuniform (unit_localizes hf) (norm_pos_of hf) hg

/-- Under (S), the gain of every pilot minimizer is (1+oₚ(1))γₙ. -/
theorem unit_gain (hf : UnitDensity f v) (hg : Accurate (Icc 0 1) f v g) :
    FullGain f (unitRisk f) (unitScale f v) g := by
  refine full_gain (unit_regret hf.toUnitH1 hg) (unitScale_pos hf.toUnitH1)
    ((unit_tracks hf.toUnitH1).one ?_)
  simpa using (hindsight_unit _ _ hf).2.sub (Formula.gain_tendsto hf.toUnitH1)

end OracleCount.RegularSecond.Pilot
