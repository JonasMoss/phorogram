module
public import Penalised.FastScanGaussian
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Almost-sure uniqueness of the minimum. Separate two times by a
rational gap. Given the past up to the gap and the future increments
afterwards, a tie would prescribe a single value of the Gaussian gap. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanUnique
open MeasureTheory ProbabilityTheory Filter Set Real
open ScanGaussian OracleCount.Penalised.Local
open scoped NNReal

variable {q r T u v : ℝ}

def low (T : ℝ) (W : Path) := sInf (W '' Icc 0 T)

theorem low_continuous (T : ℝ) : Continuous (low T) :=
  isCompact_Icc.continuous_sInf (f := fun W : Path => fun t => W t) (by fun_prop)

theorem low_eq {W : Path} (hu : u ∈ Icc 0 T) (h : IsMinOn W (Icc 0 T) u) :
    low T W = W u :=
  (show IsLeast (W '' Icc 0 T) (W u) from ⟨⟨u,hu,rfl⟩,(h.isGLB hu).1⟩).csInf_eq

def pastPath (q : ℝ) (W : Path) : Path :=
  ⟨fun t => W (min (max t 0) q), by fun_prop⟩

theorem pastPath_meas (q : ℝ) : Measurable (pastPath q) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact ContinuousMap.measurable_eval _

theorem pastPath_future (hq : 0 ≤ q) :
    HasLaw (fun W => (pastPath q W,advance q W)) ((wiener.map (pastPath q)).prod wiener)
      wiener := by
  refine IndepFun.hasLaw_prod (hasLaw_map (pastPath_meas q).aemeasurable)
    ⟨(advance_meas q).aemeasurable,advance_map hq⟩ ?_
  let s : ℝ≥0 := ⟨q,hq⟩
  let past := fun W : Path => fun u : Iic s => W u.val
  let fut := fun W : Path => fun u : ℝ≥0 => W (s+u : ℝ≥0) - W s
  have h : IndepFun past fut wiener :=
    (wiener_brownian.toIsPreBrownianReal.indepFun_shift s).symm
  refine (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp h)
      (measurable_iff_comap_le.mp ?_) (measurable_iff_comap_le.mp ?_))
  · refine (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _
      (MeasurableSpace.comap past inferInstance) (pastPath q)).mpr fun t => ?_
    let i : Iic s := ⟨⟨min (max t 0) q,le_min (le_max_right ..) hq⟩, min_le_right ..⟩
    exact (measurable_pi_apply i).comp (show Measurable[
      MeasurableSpace.comap past inferInstance] past from measurable_iff_comap_le.mpr le_rfl)
  refine (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _
    (MeasurableSpace.comap fut inferInstance) (advance q)).mpr fun t => ?_
  exact (measurable_pi_apply (⟨max t 0, le_max_right ..⟩ : ℝ≥0)).comp (show Measurable[
      MeasurableSpace.comap fut inferInstance] fut from measurable_iff_comap_le.mpr le_rfl)

theorem gap_no_atom (hr : 0 < r) (T c : ℝ) :
    ∀ᵐ W : Path ∂wiener, c ≠ W r + low T (advance r W) := by
  have hl := past_future hr.le
  refine ae_of_ae_map hl.aemeasurable
    (p := fun p : ℝ × Path => c ≠ p.1 + low T p.2) ?_
  rw [hl.map_eq, ← Measure.prod_swap]
  refine ae_map_iff measurable_swap.aemeasurable ?_ |>.mpr ?_
  · exact (measurableSet_eq_fun measurable_const
      (measurable_fst.add ((low_continuous _).measurable.comp measurable_snd))).compl
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (measurableSet_eq_fun measurable_const
      (measurable_snd.add ((low_continuous _).measurable.comp measurable_fst))).compl
  filter_upwards with W
  have hn := gaussianReal_absolutelyContinuous 0 (Real.toNNReal_pos.mpr hr).ne'
  have he : ∀ᵐ x ∂gaussianReal 0 r.toNNReal, x ≠ c - low T W := by
    rw [ae_iff]
    apply hn
    simp
  filter_upwards [he] with x hx
  exact fun h => hx (eq_sub_iff_add_eq.mpr h.symm)

theorem gap (hq : 0 ≤ q) (hr : q < r) (T : ℝ) :
    ∀ᵐ W : Path ∂wiener, low q (pastPath q W) - pastPath q W q ≠
      advance q W (r-q) + low (T-r) (advance (r-q) (advance q W)) := by
  have hl := pastPath_future hq
  refine ae_of_ae_map hl.aemeasurable
    (p := fun p : Path × Path => low q p.1 - p.1 q ≠
      p.2 (r-q) + low (T-r) (advance (r-q) p.2)) ?_
  rw [hl.map_eq]
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (measurableSet_eq_fun
      (((low_continuous _).measurable.comp measurable_fst).sub
        ((ContinuousMap.measurable_eval _).comp measurable_fst))
      (((ContinuousMap.measurable_eval _).comp measurable_snd).add
        ((low_continuous _).measurable.comp ((advance_meas _).comp measurable_snd)))).compl
  filter_upwards with W
  exact gap_no_atom (sub_pos.mpr hr) _ _


theorem pastPath_eq (W : Path) (hu : u ∈ Icc 0 q) : pastPath q W u = W u := by
  simp [pastPath,max_eq_left hu.1,min_eq_left hu.2]

theorem advance_gap (W : Path) (hr : q ≤ r) (hu : 0 ≤ u) :
    advance (r-q) (advance q W) u = W (r+u) - W r := by
  have ha := sub_nonneg.mpr hr
  simp only [advance,ContinuousMap.coe_mk,max_eq_left hu,max_eq_left ha,
    max_eq_left (add_nonneg ha hu), add_sub_cancel, show q+(r-q+u) = r+u by ring]
  ring

theorem no_separated_min (hq : 0 ≤ q) (hr : q < r) (T : ℝ) :
    ∀ᵐ W : Path ∂wiener, ∀ u ∈ Icc 0 q, ∀ v ∈ Icc r T,
      IsMinOn W (Icc 0 T) u → IsMinOn W (Icc 0 T) v → False := by
  filter_upwards [gap hq hr T] with W hW u hu v hv hm hn
  have ht := hr.le.trans (hv.1.trans hv.2)
  have ha : low q (pastPath q W) = W u := by
    have he : IsMinOn (pastPath q W) (Icc 0 q) u := by
      refine isMinOn_iff.mpr fun t ht' => ?_
      rw [pastPath_eq _ hu,pastPath_eq _ ht']
      exact isMinOn_iff.mp hm t ⟨ht'.1,ht'.2.trans ht⟩
    exact (low_eq hu he).trans (pastPath_eq _ hu)
  have hb : low (T-r) (advance (r-q) (advance q W)) = W v - W r := by
    have hx : v-r ∈ Icc 0 (T-r) :=
      ⟨sub_nonneg.mpr hv.1,sub_le_sub_right hv.2 _⟩
    have he : IsMinOn (advance (r-q) (advance q W)) (Icc 0 (T-r)) (v-r) := by
      refine isMinOn_iff.mpr fun t ht' => ?_
      rw [advance_gap W hr.le hx.1,advance_gap W hr.le ht'.1,add_sub_cancel]
      exact sub_le_sub_right (isMinOn_iff.mp hn (r+t)
        ⟨add_nonneg (hq.trans hr.le) ht'.1,by linarith [ht'.2]⟩) _
    rw [low_eq hx he,advance_gap W hr.le hx.1,add_sub_cancel]
  have he : W u = W v := le_antisymm
    (isMinOn_iff.mp hm _ ⟨(hq.trans hr.le).trans hv.1,hv.2⟩)
    (isMinOn_iff.mp hn _ ⟨hu.1,hu.2.trans ht⟩)
  apply hW
  rw [ha,hb,he,pastPath_eq W ⟨hq,le_rfl⟩]
  simp only [advance,ContinuousMap.coe_mk,max_eq_left (sub_nonneg.mpr hr.le),add_sub_cancel]
  ring

/-- Almost surely the Wiener path has at most one point of minimum
on the closed interval, including either endpoint. -/
theorem unique_min (T : ℝ) :
    ∀ᵐ W : Path ∂wiener, ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
      IsMinOn W (Icc 0 T) u → IsMinOn W (Icc 0 T) v → u = v := by
  have h : ∀ᵐ W : Path ∂wiener, ∀ q r : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) < r →
      ∀ u ∈ Icc (0 : ℝ) q, ∀ v ∈ Icc (r : ℝ) T,
        IsMinOn W (Icc 0 T) u → IsMinOn W (Icc 0 T) v → False := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun r => ?_
    by_cases hq : 0 ≤ (q : ℝ)
    · by_cases hr : (q : ℝ) < r
      · filter_upwards [no_separated_min hq hr T] with W hW _ _
        exact hW
      filter_upwards with W _ hr'
      exact (hr hr').elim
    filter_upwards with W hq'
    exact (hq hq').elim
  filter_upwards [h] with W hW u hu v hv hm hn
  have aux (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
      (h₁ : IsMinOn W (Icc 0 T) a) (h₂ : IsMinOn W (Icc 0 T) b) : ¬a < b := by
    intro hab
    obtain ⟨q,haq,hqb⟩ := exists_rat_btwn hab
    obtain ⟨r,hqr,hrb⟩ := exists_rat_btwn hqb
    exact hW q r (ha.1.trans haq.le) hqr a ⟨ha.1,haq.le⟩ b ⟨hrb.le,hb.2⟩ h₁ h₂
  exact le_antisymm (not_lt.mp (aux v u hv hu hn hm)) (not_lt.mp (aux u v hu hv hm hn))

end OracleCount.Penalised.Extreme.Fast.ScanUnique
