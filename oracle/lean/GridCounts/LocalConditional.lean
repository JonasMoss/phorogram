module
public import GridCounts.LocalCommon
import Mathlib.Tactic

/-! # The conditional comparison of the two score sums

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Use the same
outside observations in the spliced sample and in an independent
proxy for the scores. Only the unshared terms need to be estimated.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Real

variable {n : ℕ} {Q : Measure ℝ} [IsProbabilityMeasure Q] {m d : ℝ}
  {A : Set ℝ} {Y : ℝ → ScorePair}

def shiftCost (A : Set ℝ) (Y : ℝ → ScorePair) (m d : ℝ) (c : ScorePair)
    (X Z : Fin n → ℝ) :=
  (2 / (n:ℝ)) * countIn A (draw n X) + (2 / √((n:ℝ)/2*m)) *
    (2 + (|fillChange A (fun t => (Y t).1) X Z - c.1| +
      |fillChange A (fun t => (Y t).2) X Z - c.2|) / d)

theorem conditional_shift (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (ha : MeasurableSet A) (hy : Measurable Y) (hv : ScoreSlides Q Y m d)
    {H : ScorePair → ℝ} (hH : Measurable H) (h1 : ∀ s, H s ∈ Icc (0:ℝ) 1)
    (c : ScorePair) (X : Fin n → ℝ) (hi : Integrable (shiftCost A Y m d c X) (iidLaw Q n)) :
    |(∫ Z, H (scoreSum Y Finset.univ (splice A X Z)) ∂iidLaw Q n) -
      ∫ Z, H (scoreSum Y Finset.univ Z + c) ∂iidLaw Q n| ≤
      ∫ Z, shiftCost A Y m d c X Z ∂iidLaw Q n := by
  let J := shared A X
  let F := fun Z => H (scoreSum Y Finset.univ (splice A X Z))
  let G := fun Z : Fin n → ℝ => H (scoreSum Y Finset.univ Z + c)
  have hs : Measurable (splice A X) :=
    (measurable_splice ha n).comp (measurable_const.prodMk measurable_id)
  have hf : Measurable F := by unfold F; fun_prop
  have hg : Measurable G := by unfold G; fun_prop
  have hr : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => refresh J z.1 z.2) :=
    (measurePreserving_fst.comp (CLT.swapOn_preserving (fun _ : Fin n => Q) J)).measurable
  let ν := iidLaw Q n
  have hfi := (local_test_integrable (P := ν.prod ν) (hf.comp hr) (fun _ => h1 _)).integral_prod_left
  have hgi := (local_test_integrable (P := ν.prod ν) (hg.comp hr) (fun _ => h1 _)).integral_prod_left
  change |(∫ Z, F Z ∂ν) - ∫ Z, G Z ∂ν| ≤ _
  rw [integral_refresh Q J hf (fun _ => h1 _), integral_refresh Q J hg (fun _ => h1 _)]
  refine (congrArg abs (integral_sub hfi hgi).symm).le.trans
    (abs_integral_le_integral_abs.trans (integral_mono (hfi.sub hgi).abs hi ?_))
  intro Z
  have h := slide_sum hn hm hd hy hv hH h1 A X (scoreSum Y Jᶜ X) (scoreSum Y Jᶜ Z + c)
  have h2 := shared_shift A Y X Z c
  change scoreSum Y Jᶜ X - (scoreSum Y Jᶜ Z + c) = _ at h2
  rw [← Prod.fst_sub, ← Prod.snd_sub, h2] at h
  simpa only [F,G,J,Function.comp_apply,Pi.sub_apply,Pi.abs_apply,splice_refresh,
    scoreSum_refresh,add_assoc,scoreTest,shiftCost] using h

end OracleCount.GridCone
