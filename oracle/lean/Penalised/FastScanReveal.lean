module
public import Penalised.FastScanOutside
public import Penalised.FastScanEnvelope
import Mathlib.Tactic

/-! Revealing both exterior paths and the three marks before testing a
candidate. No assumption on the probability of the revealed event. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanReveal
open MeasureTheory ProbabilityTheory Filter Topology Real Set
open ScanMinimum ScanExtend ScanRebuild ScanArgmin ScanOutside ScanCell
open OracleCount.Penalised.Local

abbrev View := (Path × Path) × Mark

variable {T o : ℝ}

def seen (ht : 0 < T) (o : ℝ) (W : Path) : View :=
  (outside o T W,mark ht (core o T W))

theorem seen_meas (ht : 0 < T) (o : ℝ) : Measurable (seen ht o) :=
  (outside_meas o T).prodMk ((mark_meas ht).comp (core_meas o T))

theorem given_exterior (ho : 0 ≤ o) (ht : 0 < T)
    {F : View → Segment T → ENNReal} (hf : Measurable (Function.uncurry F)) :
    (∫⁻ W, F (seen ht o W) (core o T W) ∂wiener) =
      ∫⁻ W, ∫⁻ X, F (seen ht o W) (segment T ((seen ht o W).2,X))
        ∂ScanBessel.pairLaw ∂wiener := by
  let v := fun q : (Path × Path) × Segment T => (q.1,mark ht q.2)
  let J := fun q => F (v q) q.2
  let U := fun (q : (Path × Path) × Segment T) X =>
    F (v q) (segment T ((v q).2,X))
  have hv : Measurable v := measurable_fst.prodMk ((mark_meas ht).comp measurable_snd)
  have hj : Measurable J := hf.comp (hv.prodMk measurable_snd)
  have hu : Measurable (Function.uncurry U) :=
    hf.comp ((hv.comp measurable_fst).prodMk
      ((segment_meas T).comp ((hv.snd.comp measurable_fst).prodMk measurable_snd)))
  have h := ScanOutside.split ho ht
  refine (h.lintegral_comp hj).trans (Eq.trans ?_
    (h.lintegral_comp (hu.lintegral_prod_right' (ν := ScanBessel.pairLaw))).symm)
  rw [lintegral_prod _ hj.aemeasurable,
    lintegral_prod _ (hu.lintegral_prod_right' (ν := ScanBessel.pairLaw)).aemeasurable]
  refine lintegral_congr fun y => ?_
  refine (lintegral_map (hj.comp (measurable_prodMk_left (x := y))) (restrict_meas T)).trans
    (Eq.trans ?_ (lintegral_map ((hu.lintegral_prod_right' (ν := ScanBessel.pairLaw)).comp
      (measurable_prodMk_left (x := y))) (restrict_meas T)).symm)
  have hh := disintegrate ht (F := fun p w => F (y,p) w)
    (hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  let R := fun p => ∫⁻ X, F (y,p) (segment T (p,X)) ∂ScanBessel.pairLaw
  have hr : Measurable R := Measurable.lintegral_prod_right
    (hf.comp ((measurable_const.prodMk measurable_fst).prodMk (segment_meas T)))
  exact hh.trans ((data_law ht).lintegral_comp hr).symm


def wins (ht : 0 < T) (L x o c B : ℝ) (E : Set View) : Set (Path × Path) :=
  {q | seen ht o q.1 ∈ E ∧
    ((seen ht o q.1).2,core o T q.1,q.2) ∈ event T L x o c B}

variable {E : Set View}

theorem wins_meas (ht : 0 < T) (L x o c B : ℝ) (he : MeasurableSet E) :
    MeasurableSet (wins ht L x o c B E) :=
  (((seen_meas ht o).comp measurable_fst) he).inter
    ((((seen_meas ht o).snd.comp measurable_fst).prodMk
      (((core_meas o T).comp measurable_fst).prodMk measurable_snd)) (event_meas ..))

theorem joint_mass (ho : 0 ≤ o) (ht : 0 < T) (L x c B : ℝ) (he : MeasurableSet E) :
    (wiener.prod wiener) (wins ht L x o c B E) =
      ∫⁻ W in (seen ht o) ⁻¹' E, mass T L x o c B (seen ht o W).2 ∂wiener := by
  let F := fun (y : View) (p : Segment T) =>
    wiener {U | y ∈ E ∧ (y.2,p,U) ∈ event T L x o c B}
  have hf : Measurable (Function.uncurry F) := by
    have hm : MeasurableSet {q : (View × Segment T) × Path |
        q.1.1 ∈ E ∧ (q.1.1.2,q.1.2,q.2) ∈ event T L x o c B} :=
      (measurable_fst.fst he).inter
        ((measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
          (event_meas ..))
    exact measurable_measure_prodMk_left (ν := wiener) hm
  rw [Measure.prod_apply (wins_meas ht L x o c B he),
    ← lintegral_indicator ((seen_meas ht o) he)]
  refine (given_exterior ho ht hf).trans (lintegral_congr fun W => ?_)
  by_cases h : seen ht o W ∈ E
  · rw [indicator_of_mem (show W ∈ (seen ht o) ⁻¹' E from h),mass,ScanTrim.law2,
      Measure.prod_apply (given_meas ..)]
    simp only [F,h,true_and]
    rfl
  rw [indicator_of_notMem (show W ∉ (seen ht o) ⁻¹' E from h)]
  simp [F,h]

theorem joint_real (ho : 0 ≤ o) (ht : 0 < T) (L x c B : ℝ) (he : MeasurableSet E) :
    (wiener.prod wiener).real (wins ht L x o c B E) =
      ∫ W in (seen ht o) ⁻¹' E, (mass T L x o c B (seen ht o W).2).toReal ∂wiener := by
  rw [measureReal_def,joint_mass ho ht L x c B he]
  exact (integral_toReal ((mass_meas ..).comp (seen_meas ht o).snd).aemeasurable
    (Eventually.of_forall fun W => measure_lt_top _ _)).symm

theorem bounded (ht : 0 < T) (L x o c B : ℝ) (E : Set View) :
    IntegrableOn (fun W => (mass T L x o c B (seen ht o W).2).toReal)
      (seen ht o ⁻¹' E) wiener := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (((mass_meas ..).comp (seen_meas ht o).snd).ennreal_toReal.aestronglyMeasurable) ?_
  filter_upwards with W
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact measureReal_le_one


open ScanBlocks ScanEnvelope
variable {L x C B V : ℕ → ℝ} {c a b : ℝ}

theorem upper (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, ∀ (T o : ℝ) (ht : 0 < T), 0 ≤ o → ∀ E : Set View, MeasurableSet E →
      (∀ y ∈ E, good T (L n) (V n) y.2) →
      (wiener.prod wiener).real (wins ht (L n) (x n) o (C n) (B n) E) ≤
        b * rare (x n) * wiener.real (seen ht o ⁻¹' E) := by
  filter_upwards [ScanEnvelope.upper hL hx hs hc hC hb hv hconstant] with n hn T o ht ho E he hg
  rw [joint_real ho ht _ _ _ _ he,mul_comm (b * rare _),← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (bounded ..) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem ((seen_meas ht o) he)] with W hw
  exact hn _ _ ho _ (hg _ hw)

theorem lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 16*cStar/c^2) :
    ∀ᶠ n in atTop, ∀ (T o : ℝ) (ht : 0 < T), 0 ≤ o → ∀ E : Set View, MeasurableSet E →
      (∀ y ∈ E, inside T (L n) (B n) (V n) y.2) →
      a * rare (x n) * wiener.real (seen ht o ⁻¹' E) ≤
        (wiener.prod wiener).real (wins ht (L n) (x n) o (C n) 0 E) := by
  filter_upwards [ScanEnvelope.lower hL hx hs hc hC hb hv hconstant] with n hn T o ht ho E he hg
  rw [joint_real ho ht _ _ _ _ he,mul_comm (a * rare _),← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrable_const _) (bounded ..) ?_
  filter_upwards [ae_restrict_mem ((seen_meas ht o) he)] with W hw
  exact hn _ _ ho _ (hg _ hw)

end OracleCount.Penalised.Extreme.Fast.ScanReveal
