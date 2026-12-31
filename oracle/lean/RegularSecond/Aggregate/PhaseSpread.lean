module

public import RegularSecond.Aggregate.PhasePilotRate

/-! # Explicit spread dependence for the frozen empirical pilot -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f v f' : ℝ → ℝ} {C c : ℝ}

open Anchored

variable (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
  (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')

include hf hs D hv

omit D hv in
theorem pilot_rate :
    ∃ L > (0:ℝ), Likely f fun n X => accurate f (scoreBound f f' n L) X := by
  obtain ⟨L,hL,α,hα,h⟩ := pilot_polynomial hf hs
  refine ⟨L,hL,?_⟩
  exact tendsto_measure_of_le (u := fun n : ℕ => (n:ℝ)^(-α))
    ((tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))) h

omit hs hv in
theorem radius_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, spreadRadius f f' n ≤ ε := by
  have hm (R : ℝ) : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const measurable_id.abs
  have h1 := tendsto_setIntegral_of_antitone (μ := volume) (f := f)
    (s := fun R : ℝ => {x : ℝ | R < |x|}) hm
    (fun a b hab x hx => lt_of_le_of_lt hab hx) ⟨0, D.integrable.integrableOn⟩
  have h2 : ⋂ R : ℝ, {x : ℝ | R < |x|} = ∅ := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨|x|, le_rfl⟩
  rw [h2, setIntegral_empty] at h1
  obtain ⟨R,hR,ht⟩ := ((eventually_gt_atTop 0).and
    (h1.eventually_le_const (show 0 < ε / 4 by positivity))).exists
  let B := √(2*R) * √(∫ x, v x ^ 2)
  filter_upwards [menu_pos,(hf.count_tendsto domain).eventually_ge_atTop (8*B/ε)] with n hp hu
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl | ⟨m,hmem,p,hc,rfl⟩)
  · exact he.le
  have hm' : (0:ℝ) < m := by exact_mod_cast hp m hmem
  refine (Shift.spread_tail (edge m p) D (by positivity) hR).trans ?_
  have h3 : 1/(m:ℝ) * √(2*R) * √(∫ x, v x ^ 2) ≤ ε / 4 := by
    rw [mul_assoc,one_div,inv_mul_eq_div,div_le_iff₀ hm']
    rw [div_le_iff₀ he] at hu
    change B ≤ _
    linarith only [hu,mul_le_mul_of_nonneg_right (abs_le.mp hc).1 he.le]
  linarith only [ht,h3]

omit hs in
private theorem bound_small {L ε : ℝ} (hL : 0 < L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, scoreBound f f' n L ≤ ε * fluctuation f' n := by
  have hA := D.energy_pos
  let a := √((slopeEnergy (LineSpline.pr v) / 6) ^ (1/3:ℝ))
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [radius_small hf D (show 0 < ε*a/(2*L) by positivity),
    (tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1/200)).eventually_ge_atTop (4/(ε*a)),
    eventually_gt_atTop 0] with n hr hn h0
  have hn' : (0:ℝ) < n := by exact_mod_cast h0
  have hl : 2 * (n:ℝ)^(-(1/200):ℝ) ≤ ε*a/2 := by
    rw [rpow_neg hn'.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  have hu : 2 * (n:ℝ)^(-(1/200):ℝ) + L * spreadRadius f f' n ≤ ε*a := by
    rw [le_div_iff₀ (by positivity)] at hr
    linarith
  have hscale : a * (n:ℝ)^(-(5/6):ℝ) = fluctuation f' n := by
    rw [Spline.five_sixths hA h0,← mul_assoc,show a * a⁻¹ = 1 from mul_inv_cancel₀ ha.ne',
      one_mul,pr_count,LineSpline.count_congr hv]
    rfl
  unfold scoreBound
  rw [neg_add,rpow_add hn',← hscale]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (n:ℝ)^(-(5/6):ℝ) by positivity)]

omit D hv in
/-- No tail moment is needed to make regret small in probability on the
single-grid fluctuation scale, a factor √log m₀ below the gain scale. -/
theorem regret_in_probability {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => selected f X - bestLoss eightGrids f X ≤ ε * fluctuation f' n := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  obtain ⟨L,hL,h⟩ := pilot_rate hf hs
  apply h.mono
  filter_upwards [bound_small hf D hv hL he,accurate_le hf] with n hu ha X hx
  exact (ha X _ hx).trans hu

omit hf hs in
private theorem bound_gap {L η : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hr : Tendsto (fun n => spreadRadius f f' n * √(log n)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, scoreBound f f' n L ≤ η * LineGap.gapScale f' n := by
  have hA := D.energy_pos
  let a := √((slopeEnergy (LineSpline.pr v) / 6) ^ (1/3:ℝ))
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [Spline.below_gap hA (half_pos hη),eventually_gt_atTop 1,
    hr.eventually_le_const (show 0 < η*a/(2*L) by positivity)] with n h hn hR
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := sqrt_pos.mpr (log_pos hn')
  have hg : Gap.gapScale (LineSpline.pr v) n = LineGap.gapScale f' n := by
    rw [Gap.gapScale,LineGap.gapScale,pr_count,LineSpline.count_congr hv]
  rw [hg] at h
  have he : a * (n:ℝ)^(-(5/6):ℝ) / √(log n) = LineGap.gapScale f' n := by
    rw [Spline.five_sixths hA (by omega),← mul_assoc,show a * a⁻¹ = 1 from mul_inv_cancel₀ ha.ne',
      one_mul,pr_count,LineSpline.count_congr hv,div_div]
    rfl
  have hu : L * (n:ℝ)^(-(5/6):ℝ) * spreadRadius f f' n ≤ η/2 * LineGap.gapScale f' n := by
    rw [← he,← mul_div_assoc,le_div_iff₀ hl]
    rw [le_div_iff₀ (by positivity)] at hR
    linarith only [mul_le_mul_of_nonneg_left hR (show 0 ≤ (n:ℝ)^(-(5/6):ℝ) by positivity)]
  unfold scoreBound
  linarith only [h,hu]

omit D hv in
/-- Exact recovery under the direct histogram approximation condition of
the paper. This statement has no separate integrability or log moment premise. -/
theorem exact_eight_of_spread
    (hr : Tendsto (fun n => spreadRadius f f' n * √(log n)) atTop (𝓝 0)) :
    Likely f fun _ X => Recovers f X := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  obtain ⟨L,hL,h⟩ := pilot_rate hf hs
  obtain ⟨T,hT0,hT⟩ := gap_eight hf
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e,he,heε⟩ : ∃ e > (0:ℝ), ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1,one_pos,le_top⟩
    · exact ⟨ε.toReal,ENNReal.toReal_pos hε.ne' hne,(ENNReal.ofReal_toReal hne).le⟩
  let η := min 1 (e / (2*T))
  have hη : 0 < η := by unfold η; positivity
  have hu : T * η ≤ e / 2 := by
    calc _ ≤ T * (e/(2*T)) := by gcongr; exact min_le_right _ _
         _ = _ := by field_simp
  filter_upwards [hT η ⟨hη,min_le_left _ _⟩,bound_gap D hv hL hη hr,
    accurate_le hf,Origins.pick_spec edge,menu_pos,
    ENNReal.tendsto_nhds_zero.1 h (ENNReal.ofReal (e/2)) (ENNReal.ofReal_pos.mpr (by positivity))]
    with n ht hg ha hp hm hb
  refine le_trans ?_ heε
  rw [show e = e/2 + e/2 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add hb (ht.trans (ENNReal.ofReal_le_ofReal hu))))
  intro X hX
  by_cases hx : accurate f (scoreBound f f' n L) X
  · right
    have hsel := sub_le_iff_le_add'.mp ((ha X _ hx).trans hg)
    have hpos := hm _ (hp X).1
    by_contra hno
    apply hX
    refine ⟨hpos,fun k hk p hne => ?_⟩
    by_contra! hle
    exact hno ⟨pick X,k,phase (pick X) X,p,hpos,hk,hne,hsel,hle.trans hsel⟩
  · exact .inl hx

end OracleCount.RegularSecond.Aggregate.Phases
