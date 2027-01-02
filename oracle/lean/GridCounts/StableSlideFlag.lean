module
public import GridCounts.StableSlidePairRoute
public import GridCounts.StableSlidePlan
import Mathlib.Tactic

/-! # A single flag for all near ties in a time cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The flag may choose different witnesses at different positions. A pair of nearly optimal routes gives a common witness when one avoids the open cell and the other uses a short group of knots inside it.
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

def pairConflict (T : Set ℝ) (r D γ b e : ℝ) (I : Finset ℝ)
    (v : (ℝ → ℝ) → ℤ) (w : Path × Path) : Prop :=
  (∃ y m, turnNear T 0 r γ (linePath w) y m ∧ Route (T \ Set.Ioo b e) 0 r y m) ∧
    ∃ p ∈ I, ∃ q ∈ I, ∃ j k s, PairSlide (T \ Set.Ioo b e) 0 r D γ (linePath w) p q
      (linePath w p) (linePath w q) j k s ∧ s ∈ slideBand D (v (outsideTrace b e w))

theorem pairConflict.of_routes {x y : ℕ → ℝ} {j m i k : ℕ} {w : Path × Path}
    {η e : ℝ} (hf : (T ∩ Icc 0 r).Finite) (hD : 0 < D)
    (hx : turnNear T 0 r η (linePath w) x j) (hy : turnNear T 0 r γ (linePath w) y m)
    (hys : Route (T \ Set.Ioo b e) 0 r y m) (hi : i+1 ≤ k) (hk : k+1 ≤ j)
    (hp : x (i+1) ∈ I) (hq : x k ∈ I)
    (hout : ∀ n ≤ j, n ≤ i ∨ k < n → x n ∉ Set.Ioo b e)
    (hgap : x (i+1)-x i + 3*D/4 ≤ x (k+1)-x k) (hlong : D ≤ x (k+1)-x k)
    (hv : edgeSlope (linePath w) (x k) (x (k+1)) ∈ slideBand D (v (outsideTrace b e w)))
    (hγ : η + (x k-x (i+1))^3/12 ≤ γ) : pairConflict T r D γ b e I v w := by
  have hs (n) (hn : n ≤ j) (hn' : n ≤ i ∨ k < n) :
      x n ∈ (T \ Set.Ioo b e) := ⟨hx.1.mem n hn,hout n hn hn'⟩
  have h₀ := hx.1.inc i (by omega)
  have h₁ := sub_pos.mp (hD.trans_le hlong)
  refine ⟨⟨y,m,hy,hys⟩,_,hp,_,hq,x i,x (k+1),_,?_,hv⟩
  exact ⟨⟨hs i (by omega) (Or.inl le_rfl),(hx.1.site (by omega : i ≤ j)).2⟩,
    ⟨hs _ hk (by omega),(hx.1.site hk).2⟩,h₀,hx.1.mono.monotoneOn (show i+1 ≤ j by omega) (show k ≤ j by omega) hi,
    hgap,hlong,(mul_div_cancel₀ _ (sub_pos.mpr h₁).ne').symm,
    (hx.pair_upper hf Set.sdiff_subset hi hk hs hys).trans hγ⟩

theorem SlidePlan.pair_flag (h : SlidePlan T r D γ b c H z A I Q)
    (hf : (T ∩ Icc 0 r).Finite) {w : Path × Path}
    (he : pairConflict T r D γ b (c+H) I v w)
    (hd : ∀ a ∈ A, (z-a)*(slideDir D (v (outsideTrace b (c+H) w)) -
      slideResidual b c H (slidePiece a H w) (outsideTrace b (c+H) w))^2 ≤ 1) :
    w ∈ slideFlag T r D γ b c H z A I Q v := by
  obtain ⟨⟨y,m,hy,hys⟩,p,hp,q,hq,j,k,s,hm,hv⟩ := he
  refine Set.mem_iInter₂.mpr fun a ha => ?_
  have hbc : b < c+H := by linarith only [(h.time a ha).1,(h.time a ha).2.1,h.end_lt,h.duration]
  have hout' (v) (hv : v ∈ (T \ Set.Ioo b (c+H)) ∩ Icc 0 r) : v ≤ b ∨ c+H ≤ v :=
    or_iff_not_imp_left.mpr fun hl => le_of_not_gt fun hr => hv.1.2 ⟨not_le.mp hl,hr⟩
  refine ⟨⟨?_,?_⟩,hd a ha⟩
  · obtain ⟨hl,hr,_⟩ := h.start a ha _ hp
    obtain ⟨hl',hr',_⟩ := h.start a ha _ hq
    refine ⟨p,hp,q,hq,j,k,s,?_,hv⟩
    simp only [slideReadHeight,slideView,zero_mul,sub_zero,slidePiece_height w hl hr,
      slidePiece_height w hl' hr']
    exact hm.trace hbc hout'
  intro u hu t ht hut
  obtain ⟨hl,hr,hu'⟩ := h.floor a ha u hu
  obtain ⟨hl',hr',ht'⟩ := h.floor a ha t ht
  simp only [slideReadHeight,slideView,zero_mul,sub_zero,slidePiece_height w hl hr,
    slidePiece_height w hl' hr']
  exact (hy.pair_floor hf Set.sdiff_subset hys hu' ht' hut).trace hbc hout'

def slideConflict (T : Set ℝ) (r D γ b e : ℝ) (I : Finset ℝ)
    (v : (ℝ → ℝ) → ℤ) (w : Path × Path) : Prop :=
  ∃ x y j m i, turnNear T 0 r γ (linePath w) x j ∧ turnNear T 0 r γ (linePath w) y m ∧
    Route (T \ Set.Ioo b e) 0 r y m ∧ i+2 ≤ j ∧ x (i+1) ∈ I ∧
    (∀ n ≤ j, n ≠ i+1 → x n ∉ Set.Ioo b e) ∧ x (i+1)-x i + 3*D/4 ≤ x (i+2)-x (i+1) ∧
    D ≤ x (i+2)-x (i+1) ∧
    edgeSlope (linePath w) (x (i+1)) (x (i+2)) ∈ slideBand D (v (outsideTrace b e w))

theorem slideConflict.pair {e : ℝ} {w : Path × Path}
    (he : slideConflict T r D γ b e I v w) (hf : (T ∩ Icc 0 r).Finite) (hD : 0 < D) :
    pairConflict T r D γ b e I v w := by
  obtain ⟨x,y,j,m,i,hx,hy,hys,hi,hi',hout,h₁,h₂,hv⟩ := he
  have hm := hx.freeSlide hD hf Set.sdiff_subset hy hys hi
    (fun n hn hn' => ⟨hx.1.mem n hn,hout n hn hn'⟩) h₁ h₂
  exact ⟨⟨y,m,hy,hys⟩,_,hi',_,hi',_,_,_,hm.pair,hv⟩

theorem SlidePlan.flag (h : SlidePlan T r D γ b c H z A I Q)
    (hf : (T ∩ Icc 0 r).Finite) {w : Path × Path}
    (he : slideConflict T r D γ b (c+H) I v w)
    (hd : ∀ a ∈ A, (z-a)*(slideDir D (v (outsideTrace b (c+H) w)) -
      slideResidual b c H (slidePiece a H w) (outsideTrace b (c+H) w))^2 ≤ 1) :
    w ∈ slideFlag T r D γ b c H z A I Q v :=
  h.pair_flag hf (he.pair hf h.width) hd

end OracleCount.GridCone
