module
public import GridCounts.ConeOuterGuard

/-! # Distant guards on a Brownian sample

For the finite Gaussian bound in oracle/notes/ratio-one-general.md, §3,
Lemma 1. Only times at distance at least R from the central window enter
these two guards.
-/

open MeasureTheory ProbabilityTheory Set Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.PseudoRegular

/-- The two linear guards outside the enlarged interval about b. -/
def Distant (Y : ℝ → ℝ) (b T R : ℝ) : Prop :=
  (∀ z ∈ Icc (-b) (-256-R), |Y z - Y (-256)| ≤ 20 + (-256-z)) ∧
  (∀ z ∈ Icc (257+R) (T-b), |Y z - Y 257| ≤ 20 + (z-257))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem reverse_guard_tail (h : IsBrownianReal W P) {d R : ℝ} (hd : 0 < d)
    (hR : R ≤ d) :
    P.real {ω | reverseWindow (windowMk h 0 d ω) ∈ rightGuardAfter d R}ᶜ ≤
      2*exp (-(20+R/2)) := by
  have hm := (rightGuardAfter_closed d R).measurableSet.compl
  have he : {ω | reverseWindow (windowMk h 0 d ω) ∈ rightGuardAfter d R}ᶜ =
      (reverseWindow ∘ windowMk h 0 d) ⁻¹' (rightGuardAfter d R)ᶜ := rfl
  rw [he, measureReal_def,
    ← Measure.map_apply (reverseWindow_meas.comp (windowMk_meas h _ _)) hm,
    windowMk_reverse_law h le_rfl hd, Measure.map_apply (windowMk_meas h _ _) hm]
  exact rightGuardAfter_tail h le_rfl hd hR

private theorem wing_time {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hle : x ≤ d) :
    ∃ v : unitInterval, d*v.val = x :=
  ⟨⟨x/d,div_nonneg hx hd.le,(div_le_one hd).mpr hle⟩,mul_div_cancel₀ _ hd.ne'⟩

/-- The excluded tails have exponentially small cost, independent of T.
Apply time reversal on [0,b-256] and use forward increments on [b+257,T]. -/
theorem distant_guards (h : IsBrownianReal W P) {b T R : ℝ} (hR : 0 < R)
    (hb : 256+R ≤ b) (ht : b+257+R ≤ T) :
    P.real {ω | ¬ Distant (fun z => W (b+z).toNNReal ω - W b.toNNReal ω) b T R} ≤
      4*exp (-(20+R/2)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let l := b-256
  let a := b+257
  let r := T-a
  have hl : R ≤ l := by unfold l; linarith
  have hr : R ≤ r := by unfold r a; linarith
  have ha : 0 ≤ a := by unfold a; linarith
  let L := {ω | reverseWindow (windowMk h 0 l ω) ∈ rightGuardAfter l R}
  let U := {ω | windowMk h a r ω ∈ rightGuardAfter r R}
  have htail : P.real (Lᶜ ∪ Uᶜ) ≤ 4*exp (-(20+R/2)) := by
    refine (measureReal_union_le _ _).trans ((add_le_add
      (reverse_guard_tail h (hR.trans_le hl) hl)
      (rightGuardAfter_tail h ha (hR.trans_le hr) hr)).trans ?_)
    exact le_of_eq (by ring)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) htail
  filter_upwards [windowMk_ae h 0 l,windowMk_ae h a r] with ω hw hw'
  intro hbad
  by_contra hfail
  have hL : reverseWindow (windowMk h 0 l ω) ∈ rightGuardAfter l R :=
    by_contra fun hx => hfail (Or.inl hx)
  have hU : windowMk h a r ω ∈ rightGuardAfter r R :=
    by_contra fun hx => hfail (Or.inr hx)
  apply hbad
  constructor
  · rintro z ⟨hz,hz'⟩
    obtain ⟨v,hv⟩ := wing_time (x := -256-z) (hR.trans_le hl) (by linarith)
      (by unfold l; linarith)
    have he : l*(1-v.val) = b+z := by rw [mul_sub, mul_one, hv]; unfold l; ring
    have hg := hL v (by linarith)
    simp only [reverseWindow, ContinuousMap.coe_mk, hw, unitInterval.coe_symm_eq, he,
      zero_add, show (1:unitInterval).val = 1 from rfl, mul_one, hv,
      sub_sub_sub_cancel_right] at hg
    simpa only [sub_sub_sub_cancel_right, ← sub_eq_add_neg, l] using hg
  · rintro z ⟨hz,hz'⟩
    obtain ⟨v,hv⟩ := wing_time (x := z-257) (hR.trans_le hr) (by linarith)
      (by unfold r a; linarith)
    have he : a+r*v.val = b+z := by rw [hv]; unfold a; ring
    have hg := hU v (by linarith)
    rw [hw', he, hv] at hg
    simpa only [sub_sub_sub_cancel_right, a] using hg

end OracleCount.GridCone
