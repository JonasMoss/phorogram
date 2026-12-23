module

public import AlmostSure.FinalKind
public import AlmostSure.FullCompletion
public import AlmostSure.Scale
import Mathlib.Tactic

/-! # Counts of bins and counts of up-crossings

In a full partition the bins of the kind (Z,α,β) correspond to the up-crossings in Z with gap in
(α,β]. Sums over the bins and over the bins inside the blocks differ by at most the number of
blocks. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {Z Z' : Set ℝ} {α β α' β' : ℝ}

/-- The up-crossings in Z with gap in (α,β]. -/
def kindUps (X : Fin n → ℝ) (B : Bins) (Z : Set ℝ) (α β : ℝ) : ℕ :=
  Set.ncard {i : Fin n | X i ∈ Z ∧ gap X B (X i) ∈ Ioc α β}

theorem kindUps_ups (X : Fin n → ℝ) (B : Bins) (Z : Set ℝ) : kindUps X B Z (-1) 0 = ups X B Z := rfl

theorem kindUps_mono (hZ : Z ⊆ Z') (hα : α' ≤ α) (hβ : β ≤ β') :
    kindUps X B Z α β ≤ kindUps X B Z' α' β' :=
  Set.ncard_le_ncard (fun _ hi => ⟨hZ hi.1, hα.trans_lt hi.2.1, hi.2.2.trans hβ⟩) (Set.toFinite _)

theorem kindUps_congr (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (h : ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) (Z : Set ℝ) (α β : ℝ) :
    kindUps X C Z α β = kindUps X B Z α β := by
  unfold kindUps
  congr 1
  ext i
  simp only [mem_ofPred_eq, gap_congr h (Ioo_subset_Icc_self (hX i))]

theorem binGap_eq (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) {e : ℝ × ℝ} (he : e ∈ B) {x : ℝ}
    (hx : x ∈ Ico e.1 e.2) : binGap (draw n X) e x = gap X B x := by
  rw [gap_bin hB hX he (Ico_subset_Icc_self hx), binGap, cnt_draw, cnt_draw,
    mul_sampleMass X hx.1, binCount, sampleHeight]
  ring

theorem kind_draw {e : ℝ × ℝ} : HasKind Z α β (draw n X) e ↔
    ∃ i : Fin n, X i ∈ Z ∩ Ico e.1 e.2 ∧ binGap (draw n X) e (X i) ∈ Ioc α β := Iff.rfl

open Classical in
/-- **Bins of one kind and up-crossings of this kind.** -/
theorem kind_card (hB : FreePartition B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (hF : ∀ e ∈ B, Full (draw n X) e.1 e.2) (hα : -1 ≤ α)
    (hβ : β ≤ 0) : ({e ∈ B | HasKind Z α β (draw n X) e}).card = kindUps X B Z α β := by
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  obtain ⟨b, h1, h2, -⟩ := exists_index hB hX hi (full_no_contact hB hX0 hF)
  have h3 : InjOn b {i | X i ∈ Z ∧ gap X B (X i) ∈ Ioc α β} :=
    h2.mono fun i hk => show gap X B (X i) ∈ Ioc (-1:ℝ) 0 from
      ⟨hα.trans_lt hk.2.1, hk.2.2.trans hβ⟩
  rw [kindUps, ← h3.ncard_image, ← Set.ncard_coe_finset]
  congr 1
  ext e
  constructor
  · intro he
    obtain ⟨he, h6⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    obtain ⟨i, ⟨h4, h5⟩, h7⟩ := kind_draw.mp h6
    rw [binGap_eq hB hX0 he h5] at h7
    refine ⟨i, ⟨h4, h7⟩, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint (h1 i).1 he hne) (h1 i).2 h5
  · rintro ⟨i, ⟨h4, h5⟩, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(h1 i).1, kind_draw.mpr
      ⟨i, ⟨h4, (h1 i).2⟩, ?_⟩⟩)
    rwa [binGap_eq hB hX0 (h1 i).1 (h1 i).2]

/-! ### Blocks -/

theorem within_disjoint {S : Bins} (hS : ∀ e ∈ S, e.1 < e.2) {z : ℕ → ℝ} (hz : Monotone z) :
    Pairwise fun I J => Disjoint (within (z I) (z (I+1)) S) (within (z J) (z (J+1)) S) := by
  have key {I J : ℕ} (h : I < J) :
      Disjoint (within (z I) (z (I+1)) S) (within (z J) (z (J+1)) S) := by
    refine Finset.disjoint_left.mpr fun e he hd => ?_
    obtain ⟨h1, -, h2⟩ := Finset.mem_filter.mp he
    obtain ⟨-, h3, -⟩ := Finset.mem_filter.mp hd
    exact (hS e h1).not_ge (h2.trans ((hz h).trans h3))
  intro I J hIJ
  rcases lt_or_gt_of_ne hIJ with h | h
  · exact key h
  · exact (key h).symm

theorem ends_monotone (n : ℕ) : Monotone (ends n) := fun I J h => by
  unfold ends
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- The bins that lie in no block are at most as many as the blocks. -/
theorem card_crossing (hn : 0 < n) (hB : FreePartition B) {S : Bins} (hS : S ⊆ B) :
    (S \ (Finset.range (blockNum n)).biUnion fun J => within (ends n J) (ends n (J+1)) S).card ≤
      blockNum n := by
  classical
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast blockNum_pos hn
  have key (e : ℝ × ℝ) (he : e ∈ S \ (Finset.range (blockNum n)).biUnion fun J =>
      within (ends n J) (ends n (J+1)) S) :
      ⌊blockNum n * e.1⌋₊ < blockNum n ∧ e.1 < ends n (⌊blockNum n * e.1⌋₊+1) ∧
        ends n (⌊blockNum n * e.1⌋₊+1) < e.2 := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
    have hp := hB.proper e (hS h1)
    have h3 := Nat.floor_le (mul_nonneg hK.le hp.1)
    have h4 := Nat.lt_floor_add_one (blockNum n * e.1)
    have h5 : ⌊blockNum n * e.1⌋₊ < blockNum n := by
      rw [Nat.floor_lt (mul_nonneg hK.le hp.1)]
      nlinarith [hp.2.1.trans_le hp.2.2]
    refine ⟨h5, ?_, ?_⟩
    · rw [ends, lt_div_iff₀ hK, mul_comm]; exact_mod_cast h4
    · by_contra! h6
      refine h2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr h5,
        Finset.mem_filter.mpr ⟨h1, ?_, h6⟩⟩)
      rw [ends, div_le_iff₀ hK]; exact h3.trans_eq (mul_comm _ _)
  refine (Finset.card_le_card_of_injOn (t := Finset.range (blockNum n))
    (fun e => ⌊(blockNum n : ℝ) * e.1⌋₊) (fun e he => Finset.mem_coe.mpr (Finset.mem_range.mpr
      (key e he).1)) fun e he d hd hed => ?_).trans_eq (Finset.card_range _)
  by_contra hne
  have h1 := key e he
  have h2 := key d hd
  simp only at hed
  rw [hed] at h1
  exact Set.disjoint_left.mp (hB.disjoint (hS (Finset.mem_sdiff.mp he).1)
    (hS (Finset.mem_sdiff.mp hd).1) hne) ⟨h1.2.1.le, h1.2.2⟩ ⟨h2.2.1.le, h2.2.2⟩

/-- The sum over the blocks, for weights φ that may depend on the block. -/
theorem blocks_eq (hB : FreePartition B) {S : Bins} (hS : S ⊆ B) (φ : ℝ × ℝ → ℝ) :
    ∑ J ∈ Finset.range (blockNum n), ∑ e ∈ within (ends n J) (ends n (J+1)) S, φ e =
      ∑ e ∈ (Finset.range (blockNum n)).biUnion fun J => within (ends n J) (ends n (J+1)) S, φ e :=
  (Finset.sum_biUnion fun _ _ _ _ h => within_disjoint (fun e he => (hB.proper e (hS he)).2.1)
    (ends_monotone n) h).symm

theorem blocks_sub (S : Bins) :
    ((Finset.range (blockNum n)).biUnion fun J => within (ends n J) (ends n (J+1)) S) ⊆ S :=
  Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _

/-- **Bins and blocks**: sums with weights of size at most one differ by the number of blocks. -/
theorem blocks_sum (hn : 0 < n) (hB : FreePartition B) {S : Bins} (hS : S ⊆ B) {φ : ℝ × ℝ → ℝ}
    (hφ : ∀ e, |φ e| ≤ 1) :
    |∑ e ∈ S, φ e - ∑ J ∈ Finset.range (blockNum n),
      ∑ e ∈ within (ends n J) (ends n (J+1)) S, φ e| ≤ blockNum n := by
  classical
  rw [blocks_eq hB hS, ← Finset.sum_sdiff (blocks_sub (n := n) S), add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => hφ e).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_crossing hn hB hS

theorem blocks_le (hB : FreePartition B) {S : Bins} (hS : S ⊆ B) {φ : ℝ × ℝ → ℝ}
    (hφ : ∀ e, 0 ≤ φ e) : ∑ J ∈ Finset.range (blockNum n),
      ∑ e ∈ within (ends n J) (ends n (J+1)) S, φ e ≤ ∑ e ∈ S, φ e := by
  rw [blocks_eq hB hS]
  exact Finset.sum_le_sum_of_subset_of_nonneg (blocks_sub S) fun e _ _ => hφ e

theorem occ_within (w : Batch) (a b : ℝ) (B : Bins) : occ w (within a b B) = within a b (occ w B) :=
  Finset.filter_comm _ _ _

/-- The total of a sum over the bins, up to the bins that cross a block end. -/
theorem total_sum (hn : 0 < n) (hB : FreePartition B) {w : Batch} {φ : ℝ × ℝ → ℝ}
    (hφ : ∀ e, |φ e| ≤ 1) :
    |∑ e ∈ occ w B, φ e - total (fun _ _ P => ∑ e ∈ P, φ e) (blockNum n) (ends n) w B| ≤
      blockNum n := by
  simp only [total, occ_within]
  exact blocks_sum hn hB (Finset.filter_subset _ _) hφ

end OracleCount.AlmostSure
