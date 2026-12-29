module
public import GridCounts.StableSlidePlan
import Mathlib.Tactic

/-! # A single flag for all near ties in a time cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The flag may choose different witnesses at different positions. A pair of nearly optimal routes gives a common witness when one avoids the open cell and the other uses only the proposed knot inside it.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slideFlag (T : Set ℝ) (r D γ b c H z : ℝ) (A I Q : Finset ℝ)
    (v : (ℝ → ℝ) → ℤ) : Set (Path × Path) :=
  ⋂ a ∈ A, slideView b c H a ⁻¹' slideStart (T \ Set.Ioo b (c+H)) r D γ b c H a z v I Q

variable {T : Set ℝ} {r D γ b c H z : ℝ} {v : (ℝ → ℝ) → ℤ} {A I Q : Finset ℝ}

theorem measurableSet_slideFlag (hf : (T ∩ Icc 0 r).Finite) (hD : 0 < D) (hv : Measurable v) :
    MeasurableSet (slideFlag T r D γ b c H z A I Q v) := by
  have hf' : ((T \ Set.Ioo b (c+H)) ∩ Icc 0 r).Finite :=
    hf.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  refine MeasurableSet.biInter A.countable_toSet fun a _ =>
    MeasurableSet.preimage ?_ (measurable_slideView b c H a)
  refine (measurableSet_slideCopy hf' hD hv 0).inter (measurableSet_le ?_ measurable_const)
  have hd : Measurable (slideDir D) := measurable_of_countable _
  unfold slideResidual
  fun_prop

theorem SlidePlan.flag_bound (h : SlidePlan T r D γ b c H z A I Q)
    (hf : (T ∩ Icc 0 r).Finite) (hv : Measurable v) :
    A.card * lineLaw.real (slideFlag T r D γ b c H z A I Q v) ≤
      2*exp 1 * lineLaw.real {w | slideHit T r b (c+H) γ w} := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans (h.mass hf hv)
  exact fun a ha => measureReal_mono
    (Set.iInter₂_subset_of_subset a ha Set.Subset.rfl) (measure_ne_top _ _)

def slideConflict (T : Set ℝ) (r D γ b e : ℝ) (I : Finset ℝ)
    (v : (ℝ → ℝ) → ℤ) (w : Path × Path) : Prop :=
  ∃ x y j m i, turnNear T 0 r γ (linePath w) x j ∧ turnNear T 0 r γ (linePath w) y m ∧
    Route (T \ Set.Ioo b e) 0 r y m ∧ i+2 ≤ j ∧ x (i+1) ∈ I ∧
    (∀ n ≤ j, n ≠ i+1 → x n ∉ Set.Ioo b e) ∧ x (i+1)-x i ≤ D/4 ∧
    D ≤ x (i+2)-x (i+1) ∧ x (i+2)-x (i+1) ≤ 4*D ∧
    |edgeTurn (linePath w) (x i) (x (i+1)) (x (i+2))| ≤ D ∧
    edgeSlope (linePath w) (x (i+1)) (x (i+2)) ∈ slideBand D (v (outsideTrace b e w))

theorem SlidePlan.flag (h : SlidePlan T r D γ b c H z A I Q)
    (hf : (T ∩ Icc 0 r).Finite) {w : Path × Path}
    (he : slideConflict T r D γ b (c+H) I v w)
    (hd : ∀ a ∈ A, (z-a)*(slideDir D (v (outsideTrace b (c+H) w)) -
      slideResidual b c H (slidePiece a H w) (outsideTrace b (c+H) w))^2 ≤ 1) :
    w ∈ slideFlag T r D γ b c H z A I Q v := by
  obtain ⟨x,y,j,m,i,hx,hy,hys,hi,hi',hout,h₁,h₂,h₃,ht,hv⟩ := he
  refine Set.mem_iInter₂.mpr fun a ha => ?_
  have hbc : b < c+H := by linarith only [(h.time a ha).1,(h.time a ha).2.1,h.end_lt,h.duration]
  have hout' (v) (hv : v ∈ (T \ Set.Ioo b (c+H)) ∩ Icc 0 r) : v ≤ b ∨ c+H ≤ v :=
    or_iff_not_imp_left.mpr fun hl => le_of_not_gt fun hr => hv.1.2 ⟨not_le.mp hl,hr⟩
  refine ⟨⟨?_,?_⟩,hd a ha⟩
  · obtain ⟨hl,hr,_⟩ := h.start a ha _ hi'
    have hm := hx.slideSite h.width hf Set.sdiff_subset hy hys hi
      (fun n hn hn' => ⟨hx.1.mem n hn,hout n hn hn'⟩) h₁ h₂ h₃ ht
    refine ⟨x (i+1),hi',x i,x (i+2),_,?_,hv⟩
    simp only [slideReadHeight,slideView,zero_mul,sub_zero,slidePiece_height w hl hr]
    exact hm.trace hbc hout'
  intro q hq
  obtain ⟨hl,hr,hq'⟩ := h.floor a ha q hq
  simp only [slideReadHeight,slideView,zero_mul,sub_zero,slidePiece_height w hl hr]
  exact (hy.slide_floor hf Set.sdiff_subset hys hq').trace hbc hout'

end OracleCount.GridCone
