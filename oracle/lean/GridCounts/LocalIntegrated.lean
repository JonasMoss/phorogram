module
public import GridCounts.LocalConditional
public import GridCounts.LocalProxy
import Mathlib.Tactic

/-! # Independence up to the mean cost of the score shift

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Integrate the
conditional bound, retaining the window record in every test.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem score_proxy {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ} {A B : Set ℝ}
    {Y : ℝ → ScorePair} {m d : ℝ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hp : P.real (A ∪ B) < 1)
    (hy : Measurable Y) (hv : ScoreSlides (outsideLaw P (A ∪ B)) Y m d)
    (c : ScorePair) (hi : Integrable (fun z => shiftCost (A ∪ B) Y m d c z.1 z.2)
      ((iidLaw P n).prod (iidLaw (outsideLaw P (A ∪ B)) n))) :
    jointGap P n A B (scoreSum Y Finset.univ)
      ((iidLaw (outsideLaw P (A ∪ B)) n).map (fun Z => scoreSum Y Finset.univ Z + c))
      (∫ z, shiftCost (A ∪ B) Y m d c z.1 z.2
        ∂(iidLaw P n).prod (iidLaw (outsideLaw P (A ∪ B)) n)) := by
  have := outside_probability P (ha.union hb) hp
  let μ := iidLaw P n
  let ν := iidLaw (outsideLaw P (A ∪ B)) n
  have hs := measurable_scoreSum hy (Finset.univ : Finset (Fin n))
  refine local_proxy ha hb hp hs (by fun_prop) fun H hH h1 => ?_
  have hf := local_test_integrable (P := μ.prod ν) (hH.comp
    (measurable_fst.prodMk (hs.comp (measurable_splice (ha.union hb) n))))
    (fun _ => h1 _ _)
  have hg := local_test_integrable (P := μ.prod ν) (hH.comp
    (measurable_fst.prodMk ((hs.comp measurable_snd).add_const c))) (fun _ => h1 _ _)
  refine (congrArg abs (congrArg₂ (· - ·) (integral_prod _ hf) (integral_prod _ hg))).le.trans ?_
  rw [integral_prod _ hi]
  refine (congrArg abs (integral_sub hf.integral_prod_left hg.integral_prod_left).symm).le.trans
    (abs_integral_le_integral_abs.trans (integral_mono_ae
      (hf.integral_prod_left.sub hg.integral_prod_left).abs hi.integral_prod_left ?_))
  filter_upwards [hi.prod_right_ae] with X hX
  have hx : Measurable (H X) := hH.comp (measurable_const.prodMk measurable_id)
  exact conditional_shift hn hm hd (ha.union hb) hy hv hx (h1 X) c X hX

end OracleCount.GridCone
