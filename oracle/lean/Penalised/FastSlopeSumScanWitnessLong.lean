module
public import Penalised.FastSlopeSumScanCountBase
import Mathlib.Tactic

/-! Long ends count collapsed interfaces, up to the two boundary strips.
See oracle/notes/response-profile.md, Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitnessLong
open Set MeasureTheory ShapeReplace SlopeSumRunScale SlopeSumBounds SlopeSumSelector
  SlopeSumScanCountBase
open scoped Classical

variable {n : ℕ} {f : ℝ → ℝ} {Y : Fin n → ℝ} {B D : Bins}
  {x y a b h L p δ R T r M : ℝ} {I : Set ℝ}

theorem upper (hB : Piece x (x+tileWidth h L) B) (hh : 0 < h) (hL : 0 < L)
    (hw : ∀ e ∈ B, h/L^6 < e.2-e.1 → r ≤ (e.2-e.1)/h) (hr : 0 < r) :
    ((chosen false h L I B).card:ℝ) ≤ L^4/r := by
  have ht : x < x+tileWidth h L := lt_add_of_pos_right _ (by unfold tileWidth; positivity)
  have hsub : chosen false h L I B ⊆ B := Finset.Subset.trans (Finset.filter_subset ..)
    (Finset.filter_subset ..)
  have H : ∑ _e ∈ chosen false h L I B, r*h ≤ ∑ e ∈ B, (e.2-e.1) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e he _ => sub_nonneg.mpr (hB.proper _ he).2.1.le))
    exact Finset.sum_le_sum fun e he => (le_div_iff₀ hh).mp (hw e (hsub he)
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
  rw [ShapePatch.sum_length hB ht,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul,
    tileWidth,← mul_assoc,mul_comm h] at H
  exact (le_div_iff₀ hr).mpr (le_of_mul_le_mul_right H hh)

private theorem subset (hB : Piece x y B) (hs : Separated f Y B h L p δ R T)
    (hh : 0 < h) (hδ : 0 < δ) (ht : h/L^6 < δ*h) (hab : a ≤ b)
    (hD : D ⊆ B.filter (accept false h L)) (hi : ∀ e ∈ D, e.2 ∈ Icc a b) :
    (D.card:ℝ) ≤ 1+(b-a)/(δ*h) := by
  have hp := mul_pos hδ hh
  let I := fun e : ℝ × ℝ => Ioc e.2 (e.2+δ*h)
  have hd : (D : Set (ℝ × ℝ)).PairwiseDisjoint I := by
    intro e he d hd hne
    apply Set.disjoint_left.mpr
    intro t ht₁ ht₂
    have hsub : D ⊆ chosen false h L univ B := by simpa [chosen] using hD
    have gap : δ*h ≤ |e.2-d.2| := apart hB hs ht (hsub he) (hsub hd) hne
    exact gap.not_gt (abs_lt.mpr
      ⟨by linarith only [ht₂.1,ht₁.2],by linarith only [ht₁.1,ht₂.2]⟩)
  have hu : volume.real (⋃ e ∈ D, I e) ≤ volume.real (Ioc a (b+δ*h)) :=
    measureReal_mono (iUnion₂_subset fun e he => Ioc_subset_Ioc (hi e he).1
      (add_le_add (hi e he).2 le_rfl))
  have hlen (e : ℝ × ℝ) : volume.real (I e) = δ*h := by
    rw [show I e = Ioc e.2 (e.2+δ*h) from rfl,
      Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hp.le),add_sub_cancel_left]
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc),
    Real.volume_real_Ioc_of_le (hab.trans (le_add_of_nonneg_right hp.le))] at hu
  simp only [hlen,Finset.sum_const,nsmul_eq_mul] at hu
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith only [hu]

theorem discard (hB : Piece x (x+tileWidth h L) B) (hs : Separated f Y B h L p δ R T)
    (hh : 0 < h) (hδ : 0 < δ) (ht : h/L^6 < δ*h) (hM : 0 ≤ M) :
    ((B.filter (accept false h L)).card:ℝ) - (chosen false h L (trim x h L M) B).card ≤ 2*(1+M/δ) := by
  let D := B.filter (accept false h L)
  let y := x+tileWidth h L
  let P := fun e : ℝ × ℝ => e.2 ∈ Ioo (x+M*h) (y-M*h)
  let A := D.filter fun e => e.2 ∈ Icc x (x+M*h)
  let C := D.filter fun e => e.2 ∈ Icc (y-M*h) y
  have hmh := mul_nonneg hM hh.le
  have hl : (A.card:ℝ) ≤ 1+M/δ := by
    refine (subset (D := A) hB hs hh hδ ht
      (show x ≤ x+M*h from le_add_of_nonneg_right hmh)
      (Finset.filter_subset ..) (fun _ h => (Finset.mem_filter.mp h).2)).trans_eq ?_
    rw [add_sub_cancel_left,mul_div_mul_right _ _ hh.ne']
  have hr : (C.card:ℝ) ≤ 1+M/δ := by
    refine (subset (D := C) hB hs hh hδ ht (sub_le_self y hmh)
      (Finset.filter_subset ..) (fun _ h => (Finset.mem_filter.mp h).2)).trans_eq ?_
    rw [sub_sub_cancel,mul_div_mul_right _ _ hh.ne']
  have hu : D.filter (fun e => ¬P e) ⊆ A ∪ C := by
    intro e he
    obtain ⟨he,hout⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hl,hy⟩ := hB.proper e (Finset.mem_filter.mp he).1
    rcases le_or_gt e.2 (x+M*h) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hx.trans hl.le,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨he,le_of_not_gt fun h' => hout ⟨h,h'⟩,hy⟩)
  have hn := (Finset.card_le_card hu).trans (Finset.card_union_le A C)
  have hsum : D.card ≤ (D.filter P).card + (A.card+C.card) :=
    (Finset.card_filter_add_card_filter_not (s := D) P).symm.trans_le
      (Nat.add_le_add_left hn _)
  have heq : chosen false h L (trim x h L M) B = D.filter P := by
    ext e
    simp [chosen,D,P,trim,EventRaw.point,y]
  rw [heq]
  change (D.card:ℝ) - (D.filter P).card ≤ _
  have hc := Nat.cast_le (α := ℝ) |>.mpr hsum
  push_cast at hc
  linarith only [hl,hr,hc]
theorem lower (hB : Piece x (x+tileWidth h L) B) (hs : Separated f Y B h L p δ R T)
    (hh : 0 < h) (hL : 0 < L) (hδ : 0 < δ) (ht : h/L^6 < δ*h) (hM : 0 ≤ M)
    (hw : ∀ e ∈ B, h/L^6 < e.2-e.1 → (e.2-e.1)/h ≤ r) (hr : 0 < r) :
    (L^4 - (1+L^4/δ)/L^6)/r - 2*(1+M/δ) ≤
      ((chosen false h L (trim x h L M) B).card:ℝ) := by
  have hlen : x < x+tileWidth h L := lt_add_of_pos_right _ (by unfold tileWidth; positivity)
  have hd := discard hB hs hh hδ ht hM
  have hu := SlopeSumRunPacking.tile hB hs hh hδ ht
  let E := B.filter (accept false h L)
  have hsum : ∑ e ∈ B, (e.2-e.1) =
      (∑ e ∈ E, (e.2-e.1)) + (∑ e ∈ shorts B (h/L^6), (e.2-e.1)) := by
    have hE : E = B.filter (fun e => h/L^6 < e.2-e.1) := by ext; simp [E,accept]
    rw [hE]
    simpa [shorts] using (Finset.sum_filter_add_sum_filter_not B
      (fun e => h/L^6 < e.2-e.1) (fun e => e.2-e.1)).symm
  have hl : ∑ e ∈ E, (e.2-e.1) ≤ ∑ _e ∈ E, r*h := by
    refine Finset.sum_le_sum fun e he => (div_le_iff₀ hh).mp ?_
    exact hw _ (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  have hs' : ∑ e ∈ shorts B (h/L^6), (e.2-e.1) ≤ ∑ _e ∈ shorts B (h/L^6), h/L^6 :=
    Finset.sum_le_sum fun _ he => (Finset.mem_filter.mp he).2
  rw [ShapePatch.sum_length hB hlen,add_sub_cancel_left,tileWidth] at hsum
  rw [Finset.sum_const,nsmul_eq_mul] at hl hs'
  have htot : h*L^4 ≤ E.card*(r*h)+(1+L^4/δ)*(h/L^6) := by
    rw [hsum]
    exact add_le_add hl (hs'.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
  have hcard : (L^4 - (1+L^4/δ)/L^6)/r ≤ E.card := by
    apply (div_le_iff₀ hr).mpr
    apply le_of_mul_le_mul_left _ hh
    rw [mul_sub,← mul_div_assoc,mul_comm h (1+L^4/δ),mul_div_assoc]
    linarith only [htot]
  exact sub_le_iff_le_add.mpr (hcard.trans (sub_le_iff_le_add'.mp hd))

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitnessLong
