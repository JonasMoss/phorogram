module
public import GridCounts.StableVisitStages
import Mathlib.Tactic

/-! # A single scale with a consistent count difference

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Pick the shift before looking for a scale. The deterministic choice
can be made among any half of the prescribed coarsenings.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visitDomination.stage {S : Set ℝ} {x y : ℕ → ℝ} {j m N D : ℕ}
    {M : ℕ → ℕ} {L b A e t J K η : ℝ} {I : Finset ℕ}
    (h : visitDomination x j y m b A (e*t)) (h' : visitDomination y m x j b A (e*t))
    (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : 0 < b) (hA : 0 < A) (he : 0 < e) (ht : 0 < t) (hJ : 0 < J) (hK : 0 < K)
    (hj : (j:ℝ) ≤ J*t) (hm : (m:ℝ) ≤ J*t) (ha : A ≤ e*t)
    (hN : 0 < N) (hn : 4*J ≤ (N:ℝ)*e) (hM : ∀ i, 0 < M i)
    (hη : 0 < η) (hD : 2*J < (D:ℝ)*(e*η))
    (hi : I ⊆ range D) (hi' : (D:ℝ) ≤ 2*I.card)
    (hX : ∀ i ∈ I, let P := visitStage N M (i+1)
      ∀ r < P, ((visitBlocks b P r x j).card:ℝ) ≤ K/√(P*b))
    (hY : ∀ i ∈ I, let P := visitStage N M (i+1)
      ∀ r < P, ((visitBlocks b P r y m).card:ℝ) ≤ K/√(P*b)) :
    ∃ r < N, ∃ i < D, let n := visitStage N M i
      |(m:ℝ)-j-visitCoherentSum b n (M i) r (e/(2*A*K)*t*√((↑(n*M i):ℝ)*b)) A (e/J) η x j y m|
        ≤ 23*e*t := by
  obtain ⟨r,hr,hbd⟩ := visit_nested_offset b x y hN ht hn hj hm
  obtain ⟨i,hI,hv⟩ := visitSpread_small b N M r x j y ht he hη hm hD hi hi'
  refine ⟨r,hr,i,mem_range.mp (hi hI),?_⟩
  have hp := visitStage_pos hN hM (i+1)
  have hd := visitStage_dvd N M (i+1)
  have hr' := hr.trans_le (Nat.le_of_dvd hp hd)
  have ht' := h.remainder_at h' hx hy hb hA he ht hJ hK hj hm ha hp hr'
    (hbd _ hp hd) (hX i hI) (hY i hI)
  rw [visitStage_succ] at ht'
  let n := visitStage N M i
  let s := e/(2*A*K)*t*√((↑(n*M i):ℝ)*b)
  have hu := (visitBalance_error b (n*M i) r s A (e/J) x j y m).trans ht'
  refine (abs_sub_le _ (visitBalance b (n*M i) r s A (e/J) x j y m) _).trans ?_
  refine (add_le_add hu ((visitCoherentSum_error hη).trans ((div_le_iff₀ hη).mpr hv))).trans_eq ?_
  ring

end OracleCount.GridCone
