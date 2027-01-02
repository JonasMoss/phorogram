module
public import GridCounts.LocalRefresh
public import GridCounts.LocalWeight
import Mathlib.Tactic

/-! # Smoothing a sum of shared scores

For oracle/notes/ratio-one-general.md, §4, Lemma 4. An overlap of
mass m in a single score bounds the effect of a translation on
every test of a sum of k scores by 2 / √(k m).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Real

variable {n : ℕ} {J : Finset (Fin n)} {Y : ℝ → ScorePair}

def scoreSum (Y : ℝ → ScorePair) (J : Finset (Fin n)) (Z : Fin n → ℝ) :=
  ∑ i ∈ J, Y (Z i)

@[fun_prop]
theorem measurable_scoreSum (hy : Measurable Y) (J : Finset (Fin n)) :
    Measurable (scoreSum Y J) := by unfold scoreSum; fun_prop

theorem scoreSum_update (Y : ℝ → ScorePair) {i : Fin n} (hi : i ∈ J)
    (Z : Fin n → ℝ) (t : ℝ) :
    scoreSum Y J (Function.update Z i t) = scoreSum Y (J.erase i) Z + Y t := by
  unfold scoreSum
  rw [← Finset.sum_erase_add J _ hi, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj =>
    congrArg Y (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)

def scoreTest (Q : Measure ℝ) (Y : ℝ → ScorePair) (J : Finset (Fin n))
    (H : ScorePair → ℝ) (a : ScorePair) :=
  ∫ Z, H (scoreSum Y J Z + a) ∂iidLaw Q n

theorem slide_sum_one {Q : Measure ℝ} [IsProbabilityMeasure Q] {m : ℝ}
    {v : ScorePair} {H : ScorePair → ℝ} (hJ : J.Nonempty)
    (hm : 0 < m) (hy : Measurable Y) (hv : HasSlide Q Y m v)
    (hH : Measurable H) (h1 : ∀ s, H s ∈ Icc (0:ℝ) 1) (a : ScorePair) :
    |scoreTest Q Y J H a - scoreTest Q Y J H (a + v)| ≤ 2 / √((J.card:ℝ)*m) := by
  obtain ⟨w,w',hw,h1w,h2w,hw',h1w',h2w',he⟩ := hv
  have ht (a : ScorePair) : Measurable (fun Z => H (scoreSum Y J Z + a)) := by fun_prop
  have hu (t s : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
      t * s ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ht.1 hs.1,
        (mul_le_of_le_one_right ht.1 hs.2).trans ht.2⟩
  refine local_weight_compare hJ hm hw h1w h2w hw' h1w' h2w'
    (ht a) (fun _ => h1 _) (ht (a+v)) (fun _ => h1 _) fun i hi => ?_
  rw [integral_refresh_one Q i (F := fun Z => w (Z i) * H (scoreSum Y J Z + a)) (by fun_prop)
        (fun Z => hu _ _ (h1w _) (h1 _)),
      integral_refresh_one Q i (F := fun Z => w' (Z i) * H (scoreSum Y J Z + (a+v))) (by fun_prop)
        (fun Z => hu _ _ (h1w' _) (h1 _))]
  refine integral_congr_ae (.of_forall fun Z => ?_)
  simp only [Function.update_self,scoreSum_update Y hi]
  rw [he (fun s => H (scoreSum Y (J.erase i) Z + s + a)) (by fun_prop) (fun _ => h1 _)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  congr 2
  abel

end OracleCount.GridCone
