module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # Counting vertices left between the cuts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every remaining vertex uses a distinct marked time. The signed count
of the two ends stays between the negative and positive vertex budgets.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem VisitSections.piece_marks {ι : Type} [Fintype ι] {X : VisitSections ι} {k : ℕ}
    {S : Set ℝ} {L R u D B C : ℝ} {U : ι → Set (Fin k)} {P : Finset (Fin k)}
    {A z : Fin k → ℝ} (hx : Route S L R X.x X.j) (hm : X.marked u D B C U P A z)
    (Z : Finset ℝ) :
    (∑ s : ι × VisitRegion Z, ((X.piece Z s).card:ℝ)) ≤ P.card := by
  let I := univ.biUnion (X.piece Z)
  have hi {n : ℕ} (hn : n ∈ I) : n ≤ X.j ∧ X.x n ∈ P.image (visitTime u) := by
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hs).1
    obtain ⟨_,hj,_,_,h⟩ := hm.2 s.1
    obtain ⟨l,hl,_,he,_⟩ := h n ha hb
    exact ⟨hb.trans hj,mem_image.mpr ⟨l,hl,he.symm⟩⟩
  have hI : I.card ≤ P.card :=
    (card_le_card_of_injOn X.x (fun n hn => (hi hn).2)
      (fun _ hn _ hm he => hx.mono.injOn (hi hn).1 (hi hm).1 he)).trans card_image_le
  rw [← Nat.cast_sum,Nat.cast_le]
  rwa [show I.card = ∑ s, (X.piece Z s).card from
    card_biUnion (fun _ _ _ _ h => X.piece_disjoint hm.1 Z h)] at hI

theorem visitResidual.bounds {R : ℕ → ℕ → Prop} {X Y : Finset ℕ} {g : ℝ}
    (h : visitResidual R X Y g) : -(Y.card:ℝ) ≤ g ∧ g ≤ (X.card:ℝ) := by
  rcases h with ⟨_,rfl⟩|⟨a,b,c,d,l,h,r,t,rfl,rfl,ht,rfl⟩
  · unfold visitVertexGap
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) X.card,Nat.cast_nonneg (α:=ℝ) Y.card]
  obtain ⟨ha,hl,hb,hc,hr,hd,_⟩ := ht
  have hx : ((l-a:ℕ):ℝ) + ((b-h:ℕ):ℝ) ≤ ((b+1-a:ℕ):ℝ) := by
    exact_mod_cast (show l-a+(b-h) ≤ b+1-a by omega)
  have hy : ((r-c:ℕ):ℝ) + ((d-t:ℕ):ℝ) ≤ ((d+1-c:ℕ):ℝ) := by
    exact_mod_cast (show r-c+(d-t) ≤ d+1-c by omega)
  rw [Nat.card_Icc,Nat.card_Icc,visitGapBins,visitGapBins]
  constructor
  · linarith only [hy,Nat.cast_nonneg (α:=ℝ) (l-a),Nat.cast_nonneg (α:=ℝ) (b-h)]
  linarith only [hx,Nat.cast_nonneg (α:=ℝ) (r-c),Nat.cast_nonneg (α:=ℝ) (d-t)]

theorem visitResidual.abs_le {R : ℕ → ℕ → Prop} {X Y : Finset ℕ} {g : ℝ}
    (h : visitResidual R X Y g) : |g| ≤ (X.card:ℝ) + Y.card := by
  obtain ⟨hl,hr⟩ := h.bounds
  exact _root_.abs_le.mpr ⟨(neg_le_neg (le_add_of_nonneg_left (by positivity))).trans hl,
    hr.trans (le_add_of_nonneg_right (by positivity))⟩

end OracleCount.GridCone
