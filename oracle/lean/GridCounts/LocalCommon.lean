module
public import GridCounts.LocalSum
public import GridCounts.LocalShiftFill
public import GridCounts.LocalTelescope
import Mathlib.Tactic

/-! # The common observations in a pair of pilot sums

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Given a candidate
sample X, redraw only those outside fillers used in both sums. The
remaining shift depends on the unused fillers and the inside of X.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Real

variable {n : ℕ}

def shared (A : Set ℝ) (X : Fin n → ℝ) := Finset.univ.filter (fun i => X i ∉ A)

theorem shared_count (A : Set ℝ) (X : Fin n → ℝ) :
    (shared A X).card + countIn A (draw n X) = n := by
  change (shared A X).card + (∑ i, if X i ∈ A then 1 else 0) = n
  simp only [shared, Finset.sum_boole, Nat.cast_id]
  rw [add_comm, Finset.card_filter_add_card_filter_not]
  simp

theorem scoreSum_refresh (Y : ℝ → ScorePair) (J : Finset (Fin n)) (Z W : Fin n → ℝ) :
    scoreSum Y Finset.univ (refresh J Z W) = scoreSum Y J W + scoreSum Y Jᶜ Z := by
  unfold scoreSum
  rw [← Finset.sum_add_sum_compl J]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp [refresh,hi]
  · exact Finset.sum_congr rfl fun i hi => by simp [refresh,Finset.mem_compl.mp hi]

theorem splice_refresh (A : Set ℝ) (X Z W : Fin n → ℝ) :
    splice A X (refresh (shared A X) Z W) = refresh (shared A X) X W := by
  funext i
  by_cases h : X i ∈ A <;> simp [splice,refresh,shared,h]

theorem shared_shift (A : Set ℝ) (Y : ℝ → ScorePair) (X Z : Fin n → ℝ) (c : ScorePair) :
    scoreSum Y (shared A X)ᶜ X - (scoreSum Y (shared A X)ᶜ Z + c) =
      (fillChange A (fun t => (Y t).1) X Z - c.1, fillChange A (fun t => (Y t).2) X Z - c.2) := by
  have h1 : splice A X Z = refresh (shared A X) X Z := by
    funext i
    by_cases h : X i ∈ A <;> simp [splice,refresh,shared,h]
  have h2 : refresh (shared A X) Z Z = Z := by funext i; simp [refresh]
  have he : scoreSum Y Finset.univ (splice A X Z) - scoreSum Y Finset.univ Z - c =
      scoreSum Y (shared A X)ᶜ X - (scoreSum Y (shared A X)ᶜ Z + c) := by
    have h3 := scoreSum_refresh Y (shared A X) Z Z
    rw [h2] at h3
    rw [h1,scoreSum_refresh,h3]
    abel
  rw [← he]
  ext <;> simp [fillChange,scoreSum,Prod.fst_sum,Prod.snd_sum]

theorem slide_sum {Q : Measure ℝ} [IsProbabilityMeasure Q] {m d : ℝ}
    {Y : ℝ → ScorePair} {H : ScorePair → ℝ} (hn : 0 < n)
    (hm : 0 < m) (hd : 0 < d) (hy : Measurable Y) (hv : ScoreSlides Q Y m d)
    (hH : Measurable H) (h1 : ∀ s, H s ∈ Icc (0:ℝ) 1)
    (A : Set ℝ) (X : Fin n → ℝ) (a b : ScorePair) :
    |scoreTest Q Y (shared A X) H a - scoreTest Q Y (shared A X) H b| ≤
      (2 / (n:ℝ)) * countIn A (draw n X) +
      (2 / √((n:ℝ)/2*m)) * (2 + (|a.1 - b.1| + |a.2 - b.2|) / d) := by
  have hn' : (0:ℝ) < n := by positivity
  by_cases ht : (n:ℝ) / 2 ≤ (shared A X).card
  · have hJ := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) ht))
    have hc : 2 / √(((shared A X).card:ℝ)*m) ≤ 2 / √((n:ℝ)/2*m) := by gcongr
    refine le_add_of_nonneg_of_le (by positivity) (local_telescope (by positivity) hd ?_ a b)
    intro z t h
    exact ⟨(slide_sum_one hJ hm hy (hv t h).1 hH h1 z).trans hc,
      (slide_sum_one hJ hm hy (hv t h).2 hH h1 z).trans hc⟩
  · have hc : ((shared A X).card:ℝ) + countIn A (draw n X) = n := by
      exact_mod_cast shared_count A X
    have hu (a : ScorePair) : scoreTest Q Y (shared A X) H a ∈ Icc (0:ℝ) 1 := by
      unfold scoreTest
      refine ⟨integral_nonneg (fun _ => (h1 _).1),?_⟩
      have hi := local_test_integrable (P := iidLaw Q n)
        (F := fun Z => H (scoreSum Y (shared A X) Z + a)) (by fun_prop) (fun _ => h1 _)
      simpa using integral_mono hi (integrable_const (1:ℝ)) (fun Z => (h1 _).2)
    refine le_add_of_le_of_nonneg (le_trans (b := (1:ℝ)) ?_ ?_) (by positivity)
    · exact abs_le.mpr ⟨by linarith [(hu a).1,(hu b).2], by linarith [(hu a).2,(hu b).1]⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hn']
      linarith

end OracleCount.GridCone
