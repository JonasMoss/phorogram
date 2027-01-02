module
public import GridCounts.StableSignedCell
public import GridCounts.StableTollChoice
public import GridCounts.StableSlideRoute
import Mathlib.Tactic

/-! # Counting substantial improvements while revealing a cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Expose lattice heights in order. Each candidate saves at least g at its
reveal time, and its removal can restore the cost before any exposure
within s³/2. Both comparisons use only the exterior of the remaining gap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : ℝ → Finset ℝ → ℝ} {p : Path × Path}

def revealValue (S : Set ℝ) (L : ℝ) (W : ℝ → ℝ) :=
  segmentValue S 0 L (fee W id 0)

def revealPivot (S : Set ℝ) (L a c b s g : ℝ) (W : ℝ → ℝ) : Prop :=
  b ∈ Set.Ico a c ∧
  revealValue (S \ Set.Ico a c) L W ≤ revealValue (S \ Set.Ioo b c) L W + s^3/2 ∧
  revealValue (S \ Set.Ioo b c) L W + g < revealValue (S \ Set.Ico b c) L W

def revealHit (S : Set ℝ) (L a c : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 L x j → BestPath S (fee (linePath p) id 0) x j →
    ∃ i ≤ j, a ≤ x i ∧ x i < c

theorem revealValue.congr (hv : ∀ t ∈ S ∩ Icc 0 L, V t = W t + e) :
    revealValue S L V = revealValue S L W := by
  unfold revealValue segmentValue
  congr 1
  ext u
  simp only [mem_routeCosts]
  have he (x j) (hx : Route S 0 L x j) :
      pathCost (fee V id 0) x 0 j = pathCost (fee W id 0) x 0 j := by
    apply hx.cost_eq
    intro a ha b hb _
    simp only [fee,energy,hv a ha,hv b hb,add_sub_add_right_eq_sub]
  constructor <;> rintro ⟨x,j,hx,ht,h⟩ <;> refine ⟨x,j,hx,ht,?_⟩
  · rwa [← he x j hx]
  · rwa [he x j hx]

theorem measurable_revealValue (hs : (S ∩ Icc 0 L).Finite) :
    Measurable (revealValue S L) := by
  exact measurable_routeMinimum (F:=fun W : ℝ → ℝ => fee W id 0) hs
    (fun _ _ _ _ _ => by unfold fee energy; fun_prop) _

theorem measurableSet_revealPivot (hs : (S ∩ Icc 0 L).Finite) (a c b s g : ℝ) :
    MeasurableSet {W | revealPivot S L a c b s g W} := by
  have hm (U : Set ℝ) := measurable_revealValue
    (hs.subset (Set.inter_subset_inter_left _ (show S \ U ⊆ S from Set.sdiff_subset)))
  exact (MeasurableSet.const _).inter ((measurableSet_le (hm _) ((hm _).add_const _)).inter
    (measurableSet_lt ((hm _).add_const _) (hm _)))

theorem revealPivot.trace (hbc : b < c) (hb : a ≤ b) :
    revealPivot S L a c b s g (outsideTrace b c p) ↔
      revealPivot S L a c b s g (linePath p) := by
  have he (T : Set ℝ) (ht : T ⊆ S \ Set.Ioo b c) :
      revealValue T L (outsideTrace b c p) = revealValue T L (linePath p) := by
    apply revealValue.congr (e:= -linePath p 0)
    intro t h
    rw [← sub_eq_add_neg]
    rcases le_or_gt t b with hl|hl
    · exact outsideTrace_of_le h.2.1 hl c p
    exact outsideTrace_of_ge hbc (le_of_not_gt fun h' => (ht h.1).2 ⟨hl,h'⟩) p
  unfold revealPivot
  rw [he _ (show S \ Set.Ico a c ⊆ S \ Set.Ioo b c from fun _ h =>
      ⟨h.1,fun h' => h.2 ⟨hb.trans h'.1.le,h'.2⟩⟩),
    he _ Set.Subset.rfl,he _ (show S \ Set.Ico b c ⊆ S \ Set.Ioo b c from fun _ h =>
      ⟨h.1,fun h' => h.2 ⟨h'.1.le,h'.2⟩⟩)]

theorem revealPivot.hit (h : revealPivot S L a c b s g (linePath p))
    (hs : (S ∩ Icc 0 L).Finite) (hg : 0 ≤ g) : revealHit S L a c p := by
  intro x j hx ox
  by_contra hm
  have avoid : Route (S \ Set.Ico b c) 0 L x j :=
    ⟨hx.left,hx.right,fun i hi => ⟨hx.mem i hi,fun hh =>
      hm ⟨i,hi,h.1.1.trans hh.1,hh.2⟩⟩,hx.inc⟩
  have hv : revealValue (S \ Set.Ico b c) L (linePath p) ≤
      pathCost (fee (linePath p) id 0) x 0 j :=
    (avoid.minimum (P:=fun _ _ => True) trivial
      (hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)) _).2
      (mem_routeCosts.mpr ⟨x,j,avoid,trivial,rfl⟩)
  rw [hx.optimum_cost hs ox] at hv
  have hr : Route (S \ Set.Ioo b c) 0 L x j :=
    ⟨hx.left,hx.right,fun i hi => ⟨hx.mem i hi,fun hh =>
      hm ⟨i,hi,h.1.1.trans hh.1.le,hh.2⟩⟩,hx.inc⟩
  have hu := slide_segment_subset hs (show S \ Set.Ioo b c ⊆ S from Set.sdiff_subset)
    (hx.left ▸ hr.mem 0 (Nat.zero_le _)) (hx.right ▸ hr.mem j le_rfl)
    ((hx.site le_rfl).2.1.trans_eq hx.right) (fee (linePath p) id 0)
  exact h.2.2.not_ge (hv.trans (hu.trans (le_add_of_nonneg_right hg)))

theorem revealPivot.count (hs : (S ∩ Icc 0 L).Finite)
    (h₀ : 0 ∈ S) (hL : L ∈ S) (ha : 0 < a) (hc : c ≤ L) (hs' : 0 ≤ s)
    (I : Finset ℝ) (h : ∀ b ∈ I, revealPivot S L a c b s g W) :
    (I.card:ℝ)*g ≤ s^3/2 := by
  let U := revealValue (S \ Set.Ico a c) L W
  let F (b : ℝ) := revealValue (S \ Set.Ioo b c) L W
  have step (b : ℝ) (hb : revealPivot S L a c b s g W)
      (z : ℝ) (hz : revealPivot S L a c z s g W) (hzb : z < b) : F b + g ≤ F z := by
    refine hb.2.2.le.trans ?_
    have hsub : S \ Set.Ioo z c ⊆ S \ Set.Ico b c :=
      fun _ h => ⟨h.1,fun t => h.2 ⟨hzb.trans_le t.1,t.2⟩⟩
    exact slide_segment_subset (hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))
      hsub ⟨h₀,fun t => (ha.trans_le hz.1.1).not_ge t.1.le⟩ ⟨hL,fun t => hc.not_gt t.2⟩
      (((ha.trans_le hz.1.1).trans hz.1.2).le.trans hc) _
  have aux (I : Finset ℝ) (h : ∀ b ∈ I, revealPivot S L a c b s g W)
      (v : ℝ) (hv : v ≤ U) (hf : ∀ b ∈ I, v ≤ F b) : (I.card:ℝ)*g + v ≤ U := by
    induction I using Finset.induction_on_max generalizing v with
    | empty => simpa using hv
    | insert b J ht ih =>
      have hb := h b (mem_insert_self ..)
      have hj (z : ℝ) (hz : z ∈ J) := h z (mem_insert_of_mem hz)
      have h₁ : F b + g ≤ U := hb.2.2.le.trans (slide_segment_subset
        (hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))
        (show S \ Set.Ico a c ⊆ S \ Set.Ico b c from
          fun _ hx => ⟨hx.1,fun t => hx.2 ⟨hb.1.1.trans t.1,t.2⟩⟩)
        ⟨h₀,fun t => ha.not_ge t.1⟩ ⟨hL,fun t => hc.not_gt t.2⟩
        (((ha.trans_le hb.1.1).trans hb.1.2).le.trans hc) _)
      have hh := ih hj (F b + g) h₁ (fun z hz => step b hb z (hj z hz) (ht z hz))
      rw [card_insert_of_notMem (fun t => (ht b t).false),Nat.cast_add,Nat.cast_one]
      linarith only [hh,hf b (mem_insert_self ..)]
  have hv := aux I h (U-s^3/2) (sub_le_self _ (by positivity))
    (fun b hb => sub_le_iff_le_add.mpr (h b hb).2.1)
  linarith only [hv]

end OracleCount.GridCone
