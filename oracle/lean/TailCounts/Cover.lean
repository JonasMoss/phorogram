module

public import TailCounts.Line
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Fits and locally finite partitions of the line

The class usually intended is the set of locally finite partitions of ℝ into finite bins [l,r).
It attains exactly the same pairs (loss, number of occupied bins) as the finite fits of
`TailCounts.Line`. So the infimum and the limiting counts are the same. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {S : Set (ℝ × ℝ)} {f : ℝ → ℝ} {l r x : ℝ}

structure LinePartition (S : Set (ℝ × ℝ)) : Prop where
  proper : ∀ e ∈ S, e.1 < e.2
  sep : ∀ e ∈ S, ∀ g ∈ S, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1
  covers : ∀ t : ℝ, ∃ e ∈ S, t ∈ Ico e.1 e.2
  locallyFinite : ∀ M : ℝ, {e ∈ S | -M < e.2 ∧ e.1 < M}.Finite

/-- The histogram on S: the empirical height of the bin that contains x. -/
def partitionHist (X : Fin n → ℝ) (S : Set (ℝ × ℝ)) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ e ∈ S, x ∈ Ico e.1 e.2 then sampleHeight X h.choose.1 h.choose.2 else 0

def partitionLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set (ℝ × ℝ)) : ℝ :=
  ∫ x, (partitionHist X S x - f x) ^ 2

def partitionOccupied (X : Fin n → ℝ) (S : Set (ℝ × ℝ)) : ℕ :=
  {e ∈ S | 0 < sampleMass X e.1 e.2}.ncard

theorem same_bin (hs : ∀ e ∈ S, ∀ g ∈ S, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1) {e g : ℝ × ℝ}
    (he : e ∈ S) (hg : g ∈ S) (hx : x ∈ Ico e.1 e.2) (hy : x ∈ Ico g.1 g.2) : e = g := by
  rcases hs e he g hg with h | h | h
  · exact h
  · exact (hx.2.not_ge (h.trans hy.1)).elim
  · exact (hy.2.not_ge (h.trans hx.1)).elim

theorem LinePartition.hist_eq (h : LinePartition S) (X : Fin n → ℝ) {e : ℝ × ℝ} (he : e ∈ S)
    (hx : x ∈ Ico e.1 e.2) : partitionHist X S x = sampleHeight X e.1 e.2 := by
  have hex : ∃ e ∈ S, x ∈ Ico e.1 e.2 := ⟨e, he, hx⟩
  rw [partitionHist, dite_eq_left hex, same_bin h.sep hex.choose_spec.1 he hex.choose_spec.2 hx]

theorem sampleMass_pos_iff : 0 < sampleMass X l r ↔ ∃ k, X k ∈ Ico l r := by
  rw [sampleMass_card]
  constructor
  · intro h
    by_contra! hn
    simp [hn] at h
  · rintro ⟨k, hk⟩
    have : 0 < (Finset.univ.filter fun k => X k ∈ Ico l r).card :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hn : 0 < n := k.pos
    positivity

theorem height_eq_zero (h : ∀ k, X k ∉ Ico l r) : sampleHeight X l r = 0 := by
  have h1 : ¬ 0 < sampleMass X l r := fun h' => (sampleMass_pos_iff.mp h').elim h
  have h2 : 0 ≤ sampleMass X l r := by rw [sampleMass_card]; positivity
  rw [sampleHeight, le_antisymm (not_lt.mp h1) h2, zero_div]

/-- Dropping the empty bins of a partition changes nothing. -/
theorem LinePartition.toFit (h : LinePartition S) (X : Fin n → ℝ) :
    ∃ B, LineFit X B ∧ lineLoss f X B = partitionLoss f X S ∧
      occupied X B = partitionOccupied X S := by
  classical
  have hfin : {e ∈ S | 0 < sampleMass X e.1 e.2}.Finite := by
    choose e he hk using fun k => h.covers (X k)
    refine (finite_range e).subset fun g hg => ?_
    obtain ⟨k, hk'⟩ := sampleMass_pos_iff.mp hg.2
    exact ⟨k, same_bin h.sep (he k) hg.1 (hk k) hk'⟩
  have hB : LineFit X hfin.toFinset := by
    refine ⟨fun e he => h.proper e (hfin.mem_toFinset.mp he).1, fun e he g hg =>
      h.sep e (hfin.mem_toFinset.mp he).1 g (hfin.mem_toFinset.mp hg).1, fun k => ?_⟩
    obtain ⟨e, he, hk⟩ := h.covers (X k)
    exact ⟨e, hfin.mem_toFinset.mpr ⟨he, sampleMass_pos_iff.mpr ⟨k, hk⟩⟩, hk⟩
  refine ⟨hfin.toFinset, hB, ?_, ?_⟩
  · unfold lineLoss partitionLoss
    congr 1; funext x
    obtain ⟨e, he, hx⟩ := h.covers x
    rw [h.hist_eq X he hx]
    by_cases hp : 0 < sampleMass X e.1 e.2
    · rw [hB.histogram_eq (hfin.mem_toFinset.mpr ⟨he, hp⟩) hx]
    · rw [height_eq_zero fun k hk => hp (sampleMass_pos_iff.mpr ⟨k, hk⟩), histogram_eq_zero]
      intro g hg hxg
      obtain ⟨hg1, hg2⟩ := hfin.mem_toFinset.mp hg
      exact hp (same_bin h.sep he hg1 hx hxg ▸ hg2)
  · rw [occupied, partitionOccupied, ncard_eq_toFinset_card _ hfin]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_ofPred_eq]
    tauto

/-- Cut [l,r) out of all bins and add it as a bin. -/
private def cutIn (S : Set (ℝ × ℝ)) (l r : ℝ) : Set (ℝ × ℝ) :=
  {e | e = (l, r) ∨ ∃ g ∈ S, (e = (g.1, min g.2 l) ∧ g.1 < l) ∨ (e = (max g.1 r, g.2) ∧ r < g.2)}

private theorem LinePartition.cutIn (h : LinePartition S) (hlr : l < r) :
    LinePartition (cutIn S l r) := by
  constructor
  · rintro e (rfl | ⟨g, hg, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩)
    · exact hlr
    · exact lt_min (h.proper g hg) h1
    · exact max_lt (h.proper g hg) h1
  · rintro e (rfl | ⟨g, hg, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩) e' (rfl | ⟨g', hg', ⟨rfl, h1'⟩ | ⟨rfl, h1'⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (min_le_right _ _))
    · exact Or.inr (Or.inl (le_max_right _ _))
    · exact Or.inr (Or.inl (min_le_right _ _))
    · rcases h.sep g hg g' hg' with rfl | h' | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((min_le_left _ _).trans h'))
      · exact Or.inr (Or.inr ((min_le_left _ _).trans h'))
    · exact Or.inr (Or.inl ((min_le_right _ _).trans (hlr.le.trans (le_max_right _ _))))
    · exact Or.inr (Or.inr (le_max_right _ _))
    · exact Or.inr (Or.inr ((min_le_right _ _).trans (hlr.le.trans (le_max_right _ _))))
    · rcases h.sep g hg g' hg' with rfl | h' | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (h'.trans (le_max_left _ _)))
      · exact Or.inr (Or.inr (h'.trans (le_max_left _ _)))
  · intro t
    obtain ⟨g, hg, ht⟩ := h.covers t
    rcases lt_or_ge t l with h1 | h1
    · exact ⟨_, Or.inr ⟨g, hg, Or.inl ⟨rfl, ht.1.trans_lt h1⟩⟩, ht.1, lt_min ht.2 h1⟩
    rcases lt_or_ge t r with h2 | h2
    · exact ⟨_, Or.inl rfl, h1, h2⟩
    · exact ⟨_, Or.inr ⟨g, hg, Or.inr ⟨rfl, h2.trans_lt ht.2⟩⟩, max_le ht.1 h2, ht.2⟩
  · intro M
    have hT := h.locallyFinite M
    refine (((finite_singleton (l, r)).union (hT.image fun g => (g.1, min g.2 l))).union
      (hT.image fun g => (max g.1 r, g.2))).subset ?_
    rintro e ⟨rfl | ⟨g, hg, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩, h2, h3⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨g, ⟨hg, h2.trans_le (min_le_left _ _), h3⟩, rfl⟩)
    · exact Or.inr ⟨g, ⟨hg, h2, (le_max_left _ _).trans_lt h3⟩, rfl⟩

private theorem integer_partition : LinePartition (range fun k : ℤ => ((k : ℝ), (k : ℝ) + 1)) := by
  constructor
  · rintro _ ⟨k, rfl⟩; exact lt_add_one _
  · rintro _ ⟨k, rfl⟩ _ ⟨j, rfl⟩
    rcases lt_trichotomy k j with h | rfl | h
    · exact Or.inr (Or.inl (show (k : ℝ) + 1 ≤ j by exact_mod_cast h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (show (j : ℝ) + 1 ≤ k by exact_mod_cast h))
  · exact fun t => ⟨_, ⟨⌊t⌋, rfl⟩, Int.floor_le t, Int.lt_floor_add_one t⟩
  · intro M
    refine ((finite_Icc (⌊-M - 1⌋) ⌈M⌉).image fun k : ℤ => ((k : ℝ), (k : ℝ) + 1)).subset ?_
    rintro _ ⟨⟨k, rfl⟩, h1, h2⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · have : (⌊-M - 1⌋ : ℝ) ≤ k := (Int.floor_le _).trans (by simp only at h1; linarith)
      exact_mod_cast this
    · have : (k : ℝ) ≤ ⌈M⌉ := h2.le.trans (Int.le_ceil M)
      exact_mod_cast this

/-- Finitely many disjoint bins extend to a locally finite partition. -/
theorem exists_partition (B : Bins) (hp : ∀ e ∈ B, e.1 < e.2)
    (hs : ∀ e ∈ B, ∀ g ∈ B, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1) :
    ∃ S, LinePartition S ∧ ↑B ⊆ S := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨_, integer_partition, by simp⟩
  | insert b B hb ih =>
    obtain ⟨S, hS, hBS⟩ := ih (fun e he => hp e (Finset.mem_insert_of_mem he))
      (fun e he g hg => hs e (Finset.mem_insert_of_mem he) g (Finset.mem_insert_of_mem hg))
    refine ⟨_, hS.cutIn (hp b (Finset.mem_insert_self b B)), fun e he => ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he'
    · exact Or.inl rfl
    · have hlt := hp e (Finset.mem_insert_of_mem he')
      rcases hs e (Finset.mem_insert_of_mem he') b (Finset.mem_insert_self b B) with h | h | h
      · exact (hb (h ▸ he')).elim
      · exact Or.inr ⟨e, hBS he', Or.inl ⟨by rw [min_eq_left h], hlt.trans_le h⟩⟩
      · exact Or.inr ⟨e, hBS he', Or.inr ⟨by rw [max_eq_left h], h.trans_lt hlt⟩⟩

/-- Every fit comes from a locally finite partition by dropping empty bins. -/
theorem LineFit.toPartition (h : LineFit X B) : ∃ S, LinePartition S ∧
    partitionLoss f X S = lineLoss f X B ∧ partitionOccupied X S = occupied X B := by
  classical
  obtain ⟨S, hS, hBS⟩ := exists_partition B h.proper h.sep
  have hempty (e : ℝ × ℝ) (he : e ∈ S) (hn : e ∉ B) (k : Fin n) : X k ∉ Ico e.1 e.2 := by
    intro hk
    obtain ⟨g, hg, hk'⟩ := h.covers k
    exact hn (same_bin hS.sep he (hBS hg) hk hk' ▸ hg)
  refine ⟨S, hS, ?_, ?_⟩
  · unfold lineLoss partitionLoss
    congr 1; funext x
    obtain ⟨e, he, hx⟩ := hS.covers x
    rw [hS.hist_eq X he hx]
    by_cases hB : e ∈ B
    · rw [h.histogram_eq hB hx]
    · rw [height_eq_zero (hempty e he hB), histogram_eq_zero fun g hg hxg =>
        hB (same_bin hS.sep he (hBS hg) hx hxg ▸ hg)]
  · rw [occupied, partitionOccupied, ← ncard_coe_finset]
    congr 1
    ext e
    simp only [Finset.coe_filter, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨hBS h1, h2⟩⟩
    by_contra hn
    obtain ⟨k, hk⟩ := sampleMass_pos_iff.mp h2
    exact hempty e h1 hn k hk

/-- **The definition is the intended one.** Finite fits and locally finite partitions of the line
attain the same pairs of loss and occupied count. -/
theorem fits_eq_partitions (f : ℝ → ℝ) (X : Fin n → ℝ) :
    {p : ℝ × ℕ | ∃ B, LineFit X B ∧ p = (lineLoss f X B, occupied X B)} =
      {p | ∃ S, LinePartition S ∧ p = (partitionLoss f X S, partitionOccupied X S)} := by
  ext p
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨S, hS, h1, h2⟩ := hB.toPartition (f := f)
    exact ⟨S, hS, by rw [h1, h2]⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨B, hB, h1, h2⟩ := hS.toFit (f := f) X
    exact ⟨B, hB, by rw [h1, h2]⟩

end OracleCount
