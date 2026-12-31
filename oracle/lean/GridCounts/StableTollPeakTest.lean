module
public import GridCounts.StableTollPeaks
public import GridCounts.StableRevealPlan
import Mathlib.Tactic

/-! # Test for the last maximizer of adjusted savings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only the finite prefix through the last knot enters the measurable test.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}
variable {p s : ℕ} {y : ℕ → ℝ}
variable {L z c : ℝ} {T : Set ℝ} {V : ℝ → ℝ}

def tollPeakTest (v C : ℝ) (S : Set ℝ) (W : ℝ → ℝ) (z e : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ∃ i b, x i = z ∧ x b = e ∧ tollPeak (tollGain S 0 x (fee W id v)) j (C/8) i b

theorem Route.measurable_toll_gain (hx : Route S 0 L x j)
    (hs : (S ∩ Icc 0 L).Finite) (hi : i ≤ j) (v : ℝ) :
    Measurable fun W => tollGain S 0 x (fee W id v) i := by
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl 0) (hx.site hi).2.2))
  apply Measurable.sub
  · unfold pathCost
    exact Finset.measurable_sum _ fun _ _ => by unfold fee energy; fun_prop
  exact measurable_routeMinimum (F:=fun W : ℝ → ℝ => fee W id v) hf
    (fun _ _ _ _ _ => by unfold fee energy; fun_prop) _

theorem Route.measurableSet_tollPeakTest (hx : Route S 0 L x j)
    (hs : (S ∩ Icc 0 L).Finite) (z e v C : ℝ) :
    MeasurableSet {W | tollPeakTest v C S W z e x j} := by
  simp only [tollPeakTest,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun b => ?_
  by_cases hb : b ≤ j
  · simp only [tollPeak,Set.ofPred_and]
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun hk => ?_
    have hm := fun (k : ℕ) (hk : k ≤ j) =>
      (hx.measurable_toll_gain hs hk v).sub_const (C/8*k)
    rw [Set.ofPred_and]
    refine (measurableSet_le (hm k hk) (hm b hb)).inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt (hm k hk) (hm b hb)
  simp [tollPeak,hb]

theorem tollPeakTest.congr (he : ∀ i ≤ j, x i = y i) (h : tollPeakTest v C S W z e x j) :
    tollPeakTest v C S W z e y j := by
  obtain ⟨i,b,hi,hb,hp⟩ := h
  have hg (k : ℕ) (hk : k ≤ j) :
      tollGain S 0 y (fee W id v) k = tollGain S 0 x (fee W id v) k := by
    unfold tollGain
    rw [he k hk]
    congr 1
    simpa using pathCost_shift (fee W id v) (x:=y) (y:=x) (a:=0) (b:=0) (m:=k)
      (fun n hn => by simpa using (he n (hn.trans hk)).symm)
  exact ⟨i,b,(he i (hp.1.trans hp.2.1)).symm.trans hi,(he b hp.2.1).symm.trans hb,
    hp.restrict (fun k _ hk => (hg _ hk).le) (hg b hp.2.1)⟩

end OracleCount.GridCone
