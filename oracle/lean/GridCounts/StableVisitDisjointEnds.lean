module
public import GridCounts.StableVisitHighApart
import Mathlib.Tactic

/-! # A family of separated runs carrying a fixed count difference

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Bound the entire horizontal span before setting the height threshold.
The remaining high vertices form a nontrivial interval on each chosen run.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {W W' : ℝ → ℝ}
    {S : Set ℝ} {L b B E G F ζ M σ A η N T : ℝ}
    {Z' : Finset ℝ} {K t ρ d : ℝ} {P : ℕ}
    {i : ι × VisitRegion Z} {U V : Finset ℕ} {D e f : ℝ}


theorem VisitSections.pieceWidths.span
    (h : X.pieceWidths Z P t d D) (ht : 0 < t) (hD : 0 < D)
    (hx : Route S 0 L X.x X.j) (hj : X.b i.1 ≤ X.j)
    {a b : ℕ} (ha : a ∈ X.piece Z i) (hb : b ∈ X.piece Z i) :
    X.x b - X.x a ≤ P*D/t^2 := by
  rcases le_total a b with hab|hba
  · have hs : Finset.Ico a b ⊆ X.piece Z i := fun _ hn =>
      X.piece_between hx hj ha hb (mem_Ico.mp hn).1 (mem_Ico.mp hn).2.le
    apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
    rw [← sum_Ico_sub X.x hab, sum_mul]
    have hw := sum_le_sum (s:=Finset.Ico a b) (fun n hn => ((h i).2 n (hs hn)).2)
    rw [sum_const,nsmul_eq_mul] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card hs).trans (h i).1)) hD.le)
  exact (sub_nonpos.mpr (hx.mono.monotoneOn (X.piece_le hj hb)
    (X.piece_le hj ha) hba)).trans (by positivity)

def visitDisjointEnds (W W' : ℝ → ℝ) (X Y : VisitSections ι) (Z : Finset ℝ)
    (σ M F η B D T : ℝ) : Prop :=
  ∃ (I : Finset (ι × VisitRegion Z)) (U V : ι × VisitRegion Z → Finset ℕ),
    let H i := visitHigh W B X Y (U i) (V i)
    (∀ i ∈ I, U i ⊆ X.piece Z i ∧ V i ⊆ Y.piece Z i ∧
      visitLongEnd W' X Y σ M F η (U i) (V i) ∧
      (∃ l r : ℕ, l < r ∧ H i = Finset.Icc l r) ∧
      ((U i).card:ℝ) + (V i).card ≤ 4*F*(H i).card ∧
      σ*visitVertexGap (U i) (V i)/2 ≤ σ*visitVertexGap (U i) (H i) ∧
      visitStripsDisjoint W D X Y (U i) (H i)) ∧
    T/48 ≤ ∑ i ∈ I, σ*visitVertexGap (U i) (H i)

theorem visitHighEnds.disjoint [Fintype ι]
    (h : visitHighEnds W W' X Y Z σ M F η F 1 B (T/16))
    (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (ox : BestPath S (fee W id 0) X.x X.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (Y.a i) (Y.b i)) (Finset.Icc (Y.a l) (Y.b l))))
    (hj : ∀ i, X.b i ≤ X.j) (hm : ∀ i, Y.b i ≤ Y.j)
    (hw : X.pieceWidths Z P t d D) (ht : 0 < t) (hD : 0 < D)
    (hb : (Fintype.card ι:ℝ) ≤ E) (hz : (Z.card:ℝ) ≤ 12*E)
    (hF : 1 ≤ F) (hM : 4*F ≤ M) (hσ : |σ| ≤ 1) (hB : 8*(P*D/t^2)^2 ≤ B)
    (hl : ∀ i, visitReturns W B 0 X Y Z i = ∅)
    (h₂ : Y.endBound X Z F G) (he : T/16 + 2*(3*G+F*(20*(12*E))) ≤ T/8)
    (ha : ∀ i, ∃ e f : ℝ,
      (∀ n ∈ X.piece Z i, W' (X.x n) = W (X.x n) - (e + f*X.x n)) ∧
      (∀ n ∈ Y.piece Z i, W' (Y.x n) = W (Y.x n) - (e + f*Y.x n))) :
    visitDisjointEnds W W' X Y Z σ M F η B (P*D/t^2) T := by
  obtain ⟨I,U,V,hi,hs⟩ := h
  have hc : (I.card:ℝ) ≤ 13*E := by
    have hc := VisitSections.piece_card hy hd hm Z
    have hsub : I ⊆ univ.filter (fun i => (Y.piece Z i).Nonempty) := by
      intro i h
      obtain ⟨_,hv,hh,_⟩ := hi i h
      have hn : 0 < ((V i).card:ℝ) := by linarith [hh.2.2.1]
      exact mem_filter.mpr ⟨mem_univ _,(card_pos.mp (Nat.cast_pos.mp hn)).mono hv⟩
    have hn : (I.card:ℝ) ≤ (Fintype.card ι:ℝ)+Z.card :=
      by exact_mod_cast (card_le_card hsub).trans hc
    linarith only [hb,hz,hn]
  have hr := visit_high_retain (U:=U) (V:=V) hx hy hj hm
    (fun i hn => (hi i hn).1) (fun i hn => (hi i hn).2.1)
    (fun i hn => (hi i hn).2.2.1.1) hl hc hF hσ h₂ he hs
  let H i := visitHigh W B X Y (U i) (V i)
  refine ⟨I.filter (fun i => σ*visitVertexGap (U i) (V i)/2 ≤ σ*visitVertexGap (U i) (H i)),
    U,V,?_,hr⟩
  intro i hn
  obtain ⟨hn,hg⟩ := mem_filter.mp hn
  obtain ⟨hu,hv,hh,hh',_⟩ := hi i hn
  obtain ⟨e,f,h₁,h₂'⟩ := ha i
  refine ⟨hu,hv,hh,?_,hh',hg,visit_high_apart hx hy ox (hj _) (hm _) hu hv hh.1
    (fun _ h _ h' => hw.span ht hD hx (hj _) (hu h) (hu h')) hB
    (fun n h => h₁ n (hu h)) (fun n h => h₂' n (hv h))⟩
  have hn' : 1 < ((H i).card:ℝ) := by
    by_contra! hn'
    have hle := mul_le_mul_of_nonneg_left hn' (by linarith : 0 ≤ 4*F)
    unfold H at hle
    linarith only [hh',hle,hh.2.1,hh.2.2.1,hM,hF]
  obtain ⟨l,r,hlr,heq⟩ := visit_high_interval hx hy (hj _) (hm _) hu hv hh.1 (hl i)
    (card_pos.mp (Nat.cast_pos.mp (zero_lt_one.trans hn')))
  refine ⟨l,r,hlr.lt_of_ne ?_,heq⟩
  rintro rfl
  simp [H,heq] at hn'

end OracleCount.GridCone
