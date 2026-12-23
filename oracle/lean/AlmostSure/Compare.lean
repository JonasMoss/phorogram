module

public import AlmostSure.FullCompletion
public import AlmostSure.Paste
import Mathlib.Tactic

/-! # Counts of states and counts of partitions (for Lemma 11)

Paste the states. The counts of the states are close to the counts of the completed partition. The
error is a number of up-crossings near the block ends and in few bins. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {v q : ℝ} {f g : ℝ → ℝ} {n K : ℕ} {z : ℕ → ℝ} {X : Fin n → ℝ}

/-- The bins of F J lie in block J. -/
def InBlocks (K : ℕ) (z : ℕ → ℝ) (F : ℕ → Bins) : Prop :=
  ∀ J < K, ∀ e ∈ F J, z J ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ z (J+1)

theorem block_unique (hz : IsBlocks K z v) (hv : 0 < v) {i j : ℕ} (hi : i < K) (hj : j < K)
    {e : ℝ × ℝ} (h1 : z i ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ z (i+1))
    (h2 : z j ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ z (j+1)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [hz.mono hv (Nat.succ_le_of_lt h) hj.le]
  · linarith [hz.mono hv (Nat.succ_le_of_lt h) hi.le]

open Classical in
/-- The numbers of bins in the blocks add up. -/
theorem sum_card (hz : IsBlocks K z v) (hv : 0 < v) {F : ℕ → Bins} (hF : InBlocks K z F) :
    ∑ J ∈ Finset.range K, (F J).card = ((Finset.range K).biUnion F).card := by
  refine (Finset.card_biUnion fun i hi j hj hij => Finset.disjoint_left.mpr fun e he he' => ?_).symm
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  exact hij (block_unique hz hv hi hj (hF i hi e he) (hF j hj e he'))

theorem States.inBlocks {s : ℕ → Cells} (hs : States w K z s) :
    InBlocks K z fun J => occ w (s J).bins := fun J hJ e he =>
  let h := (hs J hJ).good.proper e he
  ⟨h.1, h.2.1, h.2.2⟩

/-- The occupied bins of B in one block. -/
theorem good_within {B : Bins} (hB : FreePartition B) (hF : ∀ e ∈ B, Full w e.1 e.2) (a b : ℝ) :
    Good w a b (occ w (within a b B)) := by
  have h1 {e} (he : e ∈ occ w (within a b B)) :
      (e ∈ B ∧ a ≤ e.1 ∧ e.2 ≤ b) ∧ 0 < cnt w e.1 e.2 := by
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp he
    exact ⟨Finset.mem_filter.mp h2, h3⟩
  refine ⟨fun e he => ?_, fun e he d hd => hB.sep e (h1 he).1.1 d (h1 hd).1.1,
    fun e he => hF e (h1 he).1.1, fun e he => (h1 he).2⟩
  exact ⟨(h1 he).1.2.1, (hB.proper e (h1 he).1.1).2.1, (h1 he).1.2.2⟩

/-- Two partitions that contain all bins of the states. In even blocks the first one uses the states
s, in odd blocks the second one. -/
theorem paste_two (h : Dens f g) (hn : 0 < n) (hz : IsBlocks K z (4*v)) (hv : 0 < v) (hq : 0 ≤ q)
    (hR : RegAt f n v q (draw n X)) {s s₀ : ℕ → Cells} (hs : States (draw n X) K z s)
    (hs₀ : States (draw n X) K z s₀) :
    ∃ B₁ B₂, FreePartition B₁ ∧ FreePartition B₂ ∧
      n * histLoss f X B₁ + n * histLoss f X B₂ ≤
        ∑ J ∈ Finset.range K, stateCost f n (draw n X) (z J) (z (J+1)) (s J) +
        ∑ J ∈ Finset.range K, stateCost f n (draw n X) (z J) (z (J+1)) (s₀ J) +
        2 * (3 * K * q + 16 * n * v^2 * ∫ x in Ioc 0 1 ∩ edges K z (2*v), g x ^ 2) ∧
      ∀ J < K, (s J).bins ⊆ B₁ ∨ (s J).bins ⊆ B₂ := by
  classical
  let u (J : ℕ) := if Even J then s J else s₀ J
  let u' (J : ℕ) := if Even J then s₀ J else s J
  have hu : States (draw n X) K z u := fun J hJ => by
    simp only [u]; split_ifs
    · exact hs J hJ
    · exact hs₀ J hJ
  have hu' : States (draw n X) K z u' := fun J hJ => by
    simp only [u']; split_ifs
    · exact hs₀ J hJ
    · exact hs J hJ
  obtain ⟨B₁, a1, a2, a3, -⟩ := paste (E := {J | Even J}) h hn hz hv hq hR hu fun J hJ => by
    simp only [mem_ofPred, Nat.even_add_one, not_not] at hJ ⊢; exact hJ
  obtain ⟨B₂, b1, b2, b3, -⟩ := paste (E := {J | ¬Even J}) h hn hz hv hq hR hu' fun J hJ => by
    simp only [mem_ofPred, Nat.even_add_one, not_not] at hJ ⊢; exact hJ
  refine ⟨B₁, B₂, a1, b1, ?_, fun J hJ => ?_⟩
  · rw [cost_eq h.cont hn X a1] at a2
    rw [cost_eq h.cont hn X b1] at b2
    have h1 : ∑ J ∈ Finset.range K, stateCost f n (draw n X) (z J) (z (J+1)) (u J) +
        ∑ J ∈ Finset.range K, stateCost f n (draw n X) (z J) (z (J+1)) (u' J) =
        ∑ J ∈ Finset.range K, stateCost f n (draw n X) (z J) (z (J+1)) (s J) +
        ∑ J ∈ Finset.range K, stateCost f n (draw n X) (z J) (z (J+1)) (s₀ J) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [u, u']; split_ifs <;> ring
    linarith
  · by_cases hJe : Even J
    · have h1 := a3 J hJe hJ
      simp only [u, ite_eq_left hJe] at h1
      exact Or.inl h1
    · have h1 := b3 J hJe hJ
      simp only [u', ite_eq_right hJe] at h1
      exact Or.inr h1

/-- The bins of the states are at most as many as the up-crossings of the two partitions. -/
theorem card_two (hn : 0 < n) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X) {s : ℕ → Cells}
    {B₁ B₂ : Bins} (h1 : FreePartition B₁) (h2 : FreePartition B₂)
    (h : ∀ J < K, (s J).bins ⊆ B₁ ∨ (s J).bins ⊆ B₂) {S : Bins} {I : Set ℝ}
    (hS : ∀ e ∈ S, (∃ J < K, e ∈ occ (draw n X) (s J).bins) ∧ Ico e.1 e.2 ⊆ I) :
    S.card ≤ ups X B₁ I + ups X B₂ I := by
  classical
  have h3 : S ⊆ (S.filter fun e => e ∈ occ (draw n X) B₁) ∪
      (S.filter fun e => e ∈ occ (draw n X) B₂) := by
    intro e he
    obtain ⟨⟨J, hJ, h4⟩, -⟩ := hS e he
    obtain ⟨h5, h6⟩ := Finset.mem_filter.mp h4
    rcases h J hJ with h7 | h7
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, Finset.mem_filter.mpr ⟨h7 h5, h6⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, Finset.mem_filter.mpr ⟨h7 h5, h6⟩⟩)
  refine (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_))
  · exact card_le_ups hn h1 hX hi (fun e he => (Finset.mem_filter.mp he).2)
      fun e he => (hS e (Finset.mem_filter.mp he).1).2
  · exact card_le_ups hn h2 hX hi (fun e he => (Finset.mem_filter.mp he).2)
      fun e he => (hS e (Finset.mem_filter.mp he).1).2

theorem occupied_two (hn : 0 < n) {s : ℕ → Cells} {B₁ B₂ : Bins}
    (h : ∀ J < K, (s J).bins ⊆ B₁ ∨ (s J).bins ⊆ B₂) (hz : IsBlocks K z v) (hv : 0 < v)
    (hs : States (draw n X) K z s) :
    ∑ J ∈ Finset.range K, (occ (draw n X) (s J).bins).card ≤ occupied X B₁ + occupied X B₂ := by
  classical
  rw [sum_card hz hv hs.inBlocks, occupied_eq hn, occupied_eq hn]
  refine (Finset.card_le_card fun e he => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨J, hJ, h4⟩ := Finset.mem_biUnion.mp he
  obtain ⟨h5, h6⟩ := Finset.mem_filter.mp h4
  rcases h J (Finset.mem_range.mp hJ) with h7 | h7
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h7 h5, h6⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h7 h5, h6⟩)

/-- **The comparison.** B is pasted from the states and C is its completion. -/
theorem compare_total (h : Dens f g) (hn : 0 < n) (hz : IsBlocks K z (4*v)) (hv : 0 < v)
    (hq : 0 ≤ q) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (hR : RegAt f n v q (draw n X)) {A : ℕ → Batch → Bins → ℝ}
    (hA : ∀ J < K, IsCount (z J) (z (J+1)) (A J)) {s : ℕ → Cells} (hs : States (draw n X) K z s)
    {B₁ B₂ : Bins} (h1 : FreePartition B₁) (h2 : FreePartition B₂)
    (h12 : ∀ J < K, (s J).bins ⊆ B₁ ∨ (s J).bins ⊆ B₂) :
    ∃ B C S, FreePartition B ∧ FreePartition C ∧ (∀ e ∈ C, Full (draw n X) e.1 e.2) ∧
      (∀ φ, histLoss φ X C = histLoss φ X B) ∧
      n * histLoss f X B ≤ ∑ J ∈ Finset.range K, stateCost f n (draw n X) (z J) (z (J+1)) (s J) +
        (3 * K * q + 16 * n * v^2 * ∫ x in Ioc 0 1 ∩ edges K z (2*v), g x ^ 2) ∧
      S ⊆ B ∧ S.card ≤ 2*K ∧
      ∑ J ∈ Finset.range K, A J (draw n X) (occ (draw n X) (s J).bins) ≤
        total A K z (draw n X) C + 2*K + ups X B₁ (edges K z (2*v)) + ups X B₂ (edges K z (2*v)) +
        ups X B (edges K z (2*v)) + ups X B (⋃ e ∈ S, Ico e.1 e.2) := by
  classical
  have hv4 : 0 < 4*v := by linarith
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  obtain ⟨B, a1, a2, -, ⟨D₁, a3, a4⟩, D₂, a5, a6⟩ :=
    paste (E := ∅) h hn hz hv hq hR hs (by simp)
  rw [cost_eq h.cont hn X a1] at a2
  obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := exists_full hn a1 hX
  set w := draw n X with hw
  set Ed := edges K z (2*v) with hEd
  let P (J : ℕ) := occ w (s J).bins
  let Q (J : ℕ) := occ w (within (z J) (z (J+1)) C)
  have hP : InBlocks K z P := hs.inBlocks
  have hQ : InBlocks K z Q := fun J _ e he => (good_within c1 c2 (z J) (z (J+1))).proper e he
  refine ⟨B, C, B.filter (· ∈ D₂), a1, c1, c2, c5, by linarith, Finset.filter_subset _ _, ?_, ?_⟩
  · refine (Finset.card_le_card fun e he => ?_).trans a5
    exact (Finset.mem_filter.mp he).2
  -- bins of the states that are lost
  have k1 : ∑ J ∈ Finset.range K, (P J \ Q J).card ≤ 2*K + (ups X B₁ Ed + ups X B₂ Ed) := by
    rw [sum_card hz hv4 (F := fun J => P J \ Q J) fun J hJ e he =>
      hP J hJ e (Finset.mem_sdiff.mp he).1]
    set U := (Finset.range K).biUnion fun J => P J \ Q J
    have hU {e} (he : e ∈ U) : ∃ J < K, e ∈ P J ∧ e ∉ Q J := by
      obtain ⟨J, hJ, h3⟩ := Finset.mem_biUnion.mp he
      exact ⟨J, Finset.mem_range.mp hJ, Finset.mem_sdiff.mp h3⟩
    have h3 : U ⊆ D₁ ∪ U.filter fun e => Ico e.1 e.2 ⊆ Ed := by
      intro e he
      obtain ⟨J, hJ, h4, h5⟩ := hU he
      obtain ⟨h6, h7⟩ := Finset.mem_filter.mp h4
      rcases a4 J hJ e h6 with h8 | h8 | h8
      · refine (h5 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨c4 e h8 ((hs J hJ).full e h6) h7, ?_⟩, h7⟩)).elim
        exact ⟨(hP J hJ e h4).1, (hP J hJ e h4).2.2⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, Ico_subset_Icc_self.trans h8⟩)
      · exact Finset.mem_union_left _ h8
    refine (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (add_le_add a3 ?_))
    refine card_two hn hX0 hi h1 h2 h12 fun e he => ?_
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp he
    obtain ⟨J, hJ, h6, -⟩ := hU h4
    exact ⟨⟨J, hJ, h6⟩, h5⟩
  -- new bins
  have k2 : ∑ J ∈ Finset.range K, (Q J \ P J).card ≤
      ups X B Ed + ups X B (⋃ e ∈ B.filter (· ∈ D₂), Ico e.1 e.2) := by
    rw [sum_card hz hv4 (F := fun J => Q J \ P J) fun J hJ e he =>
      hQ J hJ e (Finset.mem_sdiff.mp he).1]
    set U := (Finset.range K).biUnion fun J => Q J \ P J
    set V : Set ℝ := ⋃ e ∈ B.filter (· ∈ D₂), Ico e.1 e.2 with hV
    have hU {e} (he : e ∈ U) : ∃ J < K, e ∈ Q J ∧ e ∉ P J := by
      obtain ⟨J, hJ, h3⟩ := Finset.mem_biUnion.mp he
      exact ⟨J, Finset.mem_range.mp hJ, Finset.mem_sdiff.mp h3⟩
    have hUC : U ⊆ occ w C := fun e he => by
      obtain ⟨J, hJ, h4, -⟩ := hU he
      obtain ⟨h5, h6⟩ := Finset.mem_filter.mp h4
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h5).1, h6⟩
    have h3 : U ⊆ (U.filter fun e => Ico e.1 e.2 ⊆ Ed) ∪ U.filter fun e => Ico e.1 e.2 ⊆ V := by
      intro e he
      obtain ⟨J, hJ, h4, h5⟩ := hU he
      obtain ⟨h6, h7⟩ := Finset.mem_filter.mp (hUC he)
      obtain ⟨d, hd, d1, d2⟩ := c3 e h6
      rcases a6 d hd with ⟨J', hJ', h8⟩ | h8 | h8
      · have hd0 : 0 < cnt w d.1 d.2 := h7.trans_le (cnt_mono d1 d2)
        have hdC := c4 d hd ((hs J' hJ').full d h8) hd0
        have hde : d = e := by
          have hp := c1.proper e h6
          rcases c1.sep d hdC e h6 with h9 | h9 | h9
          · exact h9
          · linarith
          · linarith
        subst hde
        have h9 : d ∈ P J' := Finset.mem_filter.mpr ⟨h8, h7⟩
        have := block_unique hz hv4 hJ hJ' (hQ J hJ d h4) (hP J' hJ' d h9)
        subst this
        exact (h5 h9).elim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨he, (Ico_subset_Icc_self.trans (Icc_subset_Icc d1 d2)).trans h8⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨he, (Ico_subset_Ico d1 d2).trans ?_⟩)
        exact subset_biUnion_of_mem (u := fun e : ℝ × ℝ => Ico e.1 e.2)
          (show d ∈ B.filter (· ∈ D₂) from Finset.mem_filter.mpr ⟨hd, h8⟩)
    refine (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans ?_)
    rw [← c6 Ed, ← c6 V]
    exact add_le_add
      (card_le_ups hn c1 hX0 hi ((Finset.filter_subset _ _).trans hUC)
        fun e he => (Finset.mem_filter.mp he).2)
      (card_le_ups hn c1 hX0 hi ((Finset.filter_subset _ _).trans hUC)
        fun e he => (Finset.mem_filter.mp he).2)
  -- the counts differ by at most the number of different bins
  have k3 : ∑ J ∈ Finset.range K, A J w (P J) ≤ total A K z w C +
      ((∑ J ∈ Finset.range K, (P J \ Q J).card : ℕ) +
        (∑ J ∈ Finset.range K, (Q J \ P J).card : ℕ)) := by
    rw [total, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJ => ?_
    have hJ' := Finset.mem_range.mp hJ
    have h3 := (le_abs_self _).trans ((hA J hJ').lip w (P J) (Q J) (hs J hJ').good
      (good_within c1 c2 _ _))
    have h4 : ((symmDiff (P J) (Q J)).card : ℝ) ≤ (P J \ Q J).card + (Q J \ P J).card := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  have k1' : ((∑ J ∈ Finset.range K, (P J \ Q J).card : ℕ) : ℝ) ≤
      2*K + (ups X B₁ Ed + ups X B₂ Ed) := by exact_mod_cast k1
  have k2' : ((∑ J ∈ Finset.range K, (Q J \ P J).card : ℕ) : ℝ) ≤
      ups X B Ed + ups X B (⋃ e ∈ B.filter (· ∈ D₂), Ico e.1 e.2) := by exact_mod_cast k2
  linarith

end OracleCount.AlmostSure
