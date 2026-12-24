module
public import GridCounts.Join
public import HaarRisk.Occupied
import Mathlib.Tactic

/-! Local bin count after combining runs of empty cells. The new partition
keeps exactly the old occupied cells and preserves integrated loss. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {f : ℝ → ℝ} {n : ℕ} {B Q : Bins}

/-- Strengthening of the empty-cell merger that remembers the occupied cells. -/
theorem merge_empty_runs (hf : ContinuousOn f (Icc 0 1)) (X : Fin n → ℝ) (hB : FreePartition B) :
    ∃ Q, FreePartition Q ∧ lossOf f X Q = lossOf f X B ∧
      (∀ e : ℝ × ℝ, sampleMass X e.1 e.2 ≠ 0 → (e ∈ Q ↔ e ∈ B)) ∧
      ∀ l x r, (l,x) ∈ Q → (x,r) ∈ Q → sampleMass X l x = 0 → sampleMass X x r ≠ 0 := by
  have hex : ∃ c, ∃ Q, (FreePartition Q ∧ lossOf f X Q = lossOf f X B ∧
      ∀ e : ℝ × ℝ, sampleMass X e.1 e.2 ≠ 0 → (e ∈ Q ↔ e ∈ B)) ∧ Q.card = c :=
    ⟨_, B, ⟨hB, rfl, fun _ _ => Iff.rfl⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, hL, hO⟩, hcard⟩ := Nat.find_spec hex
  refine ⟨Q, hQ, hL, hO, fun l x r he hr h0 h1 => ?_⟩
  obtain ⟨hl,hlx,_⟩ := hQ.proper _ he
  obtain ⟨_,hxr,hr1⟩ := hQ.proper _ hr
  simp only at hl hlx hxr hr1
  have h2 : sampleMass X l r = 0 := by
    rw [← sampleMass_split X hlx.le hxr.le, h0, h1, add_zero]
  have hI (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable (fun z => f z ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hf.pow 2).mono (Icc_subset_Icc ha hb)
  have hne : (x,r) ∈ Q.erase (l,x) :=
    Finset.mem_erase.mpr ⟨fun h => hlx.ne (Prod.mk.inj h).1.symm, hr⟩
  have h3 : lossOf f X (joinBin Q l x r) = lossOf f X B := by
    rw [← hL]
    unfold lossOf joinBin
    rw [Finset.sum_insert (hQ.not_mem_join he hr), ← Finset.add_sum_erase Q _ he,
      ← Finset.add_sum_erase _ _ hne]
    simp only [binLossOf, sampleHeight, h0, h1, h2, zero_div, sub_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hI l x hl hlx.le (hxr.le.trans hr1)) (hI x r (hl.trans hlx.le) hxr.le hr1), add_assoc]
  have h4 : Nat.find hex ≤ (joinBin Q l x r).card := by
    refine Nat.find_min' hex ⟨_, ⟨hQ.join he hr, h3, ?_⟩, rfl⟩
    intro e hm
    have e0 : e ≠ (l,x) := by rintro rfl; exact hm h0
    have e1 : e ≠ (x,r) := by rintro rfl; exact hm h1
    have e2 : e ≠ (l,r) := by rintro rfl; exact hm h2
    simp [joinBin, e0, e1, e2, hO _ hm]
  have h5 := hQ.join_card he hr
  omega

/-- In a consecutive list of bins every empty nonfinal bin is followed
by a distinct occupied bin. Only the last bin may cross the right boundary. -/
theorem merge_local (hf : ContinuousOn f (Icc 0 1)) (X : Fin n → ℝ) (hB : FreePartition B)
    (u v : ℝ) : ∃ Q, FreePartition Q ∧ lossOf f X Q = lossOf f X B ∧
      (Q.filter fun e => e.1 ∈ Ico u v).card ≤ 2 * occupied X B u v + 3 := by
  obtain ⟨Q,hQ,hL,hO,hN⟩ := merge_empty_runs hf X hB
  refine ⟨Q,hQ,hL,?_⟩
  set S := Q.filter fun e => e.1 ∈ Ico u v
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image Prod.fst h
  obtain ⟨hzQ,hzI⟩ := Finset.mem_filter.mp hz
  have hz1 := (hQ.proper _ hzQ).2.1.trans_le (hQ.proper _ hzQ).2.2
  have hend (e) (he : e ∈ S.erase z) : e.2 ≤ z.1 := by
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
    have heQ := (Finset.mem_filter.mp he).1
    rcases (hQ.sep _ heQ _ hzQ).resolve_left hne with h|h
    · exact h
    exact False.elim ((hQ.proper _ hzQ).2.1.not_ge (h.trans (hmax e he)))
  let F := S.filter fun e => sampleMass X e.1 e.2 ≠ 0
  let E := (S.erase z).filter fun e => ¬ sampleMass X e.1 e.2 ≠ 0
  have hfew : (F.erase z).card ≤ occupied X B u v := by
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
    obtain ⟨he, hp⟩ := Finset.mem_filter.mp he
    have hv := (hend e (Finset.mem_erase.mpr ⟨hne,he⟩)).trans hzI.2.le
    obtain ⟨hQ',hu⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(hO _ hp).mp hQ', hu.1, hv, hp⟩
  have hsub : E.image Prod.snd ⊆ F.image Prod.fst := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨he,h0⟩ := Finset.mem_filter.mp he
    obtain ⟨heQ,hu⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase he)
    have hv := hend e he
    obtain ⟨g,hg,hge⟩ := PartitionOn.next hQ heQ (hv.trans_lt hz1)
    refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hg,?_⟩,?_⟩, hge⟩
    · rw [hge]
      exact ⟨hu.1.trans (hQ.proper _ heQ).2.1.le, hv.trans_lt hzI.2⟩
    · rw [hge]
      exact hN _ _ _ heQ (by rw [← hge]; exact hg) (not_not.mp h0)
  have hinj : InjOn Prod.snd (↑E : Set (ℝ × ℝ)) := by
    intro e he g hg heq
    have mem (a) (ha : a ∈ E) : a ∈ Q :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)).1
    rcases hQ.sep _ (mem e he) _ (mem g hg) with h|h|h
    · exact h
    · exact False.elim ((hQ.proper _ (mem g hg)).2.1.not_ge (heq.ge.trans h))
    · exact False.elim ((hQ.proper _ (mem e he)).2.1.not_ge (heq.le.trans h))
  have hE : E.card ≤ F.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hp : (F.erase z).card + E.card = (S.erase z).card := by
    unfold F E
    rw [← Finset.filter_erase]
    exact Finset.card_filter_add_card_filter_not _
  have hF : F.card ≤ (F.erase z).card + 1 := by
    by_cases h : z ∈ F
    · have := Finset.card_erase_of_mem h
      omega
    simp [Finset.erase_eq_of_notMem h]
  have := Finset.card_erase_of_mem hz
  omega

end OracleCount.HaarRisk
