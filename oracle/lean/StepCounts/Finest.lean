module

public import StepCounts.Uniform
public import StepCounts.TreeCount
import Mathlib.Tactic

/-! The finest best partition for the uniform density. For every sample in [0,1) there is exactly
one best partition whose edges include the edges of all others. It cuts at the points j/n with
exactly j observations below, so its bins are the blocks of the cells. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount
variable {n r : ℕ} {X : Fin n → ℝ} {B C : Bins} {f : ℝ → ℝ}

/-- No partition has a smaller loss ∫ (H - f)². -/
def IsBest (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : Prop :=
  FreePartition B ∧ ∀ C, FreePartition C → histLoss f X B ≤ histLoss f X C

/-- B is a best partition, and all edges of all best partitions are edges of B. -/
def IsFinest (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : Prop :=
  IsBest f X B ∧ ∀ C, IsBest f X C → ∀ e ∈ C, (∃ d ∈ B, d.1 = e.1) ∧ ∃ d ∈ B, d.2 = e.2

/-- B has r bins. From left to right they contain k 0, …, k (r-1) observations. -/
def HasContents (X : Fin n → ℝ) (B : Bins) (k : Fin r → ℕ) : Prop :=
  ∃ e : Fin r → ℝ × ℝ, StrictMono (fun i => (e i).1) ∧ (∀ d, d ∈ B ↔ d ∈ range e) ∧
    ∀ i, (Finset.univ.filter fun j => X j ∈ Ico (e i).1 (e i).2).card = k i

/-- Partitions with the same edges are equal. -/
theorem partition_eq (hB : FreePartition B) (hC : FreePartition C)
    (h1 : ∀ e ∈ C, (∃ d ∈ B, d.1 = e.1) ∧ ∃ d ∈ B, d.2 = e.2)
    (h2 : ∀ e ∈ B, (∃ d ∈ C, d.1 = e.1) ∧ ∃ d ∈ C, d.2 = e.2) : B = C := by
  have key {B C : Bins} (hB : FreePartition B) (hC : FreePartition C)
      (h1 : ∀ e ∈ C, (∃ d ∈ B, d.1 = e.1) ∧ ∃ d ∈ B, d.2 = e.2)
      (h2 : ∀ e ∈ B, (∃ d ∈ C, d.1 = e.1) ∧ ∃ d ∈ C, d.2 = e.2) : B ⊆ C := by
    intro e he
    obtain ⟨⟨u, hu, hu1⟩, v, hv, hv2⟩ := h2 e he
    obtain ⟨_, w, hw, hw2⟩ := h1 u hu
    have he' := (hB.proper e he).2.1
    have hu' := (hC.proper u hu).2.1
    have a1 : u.2 ≤ e.2 := by
      rcases hC.sep u hu v hv with rfl | h | h
      · exact hv2.le
      · exact h.trans ((hC.proper v hv).2.1.le.trans hv2.le)
      · linarith
    have a2 : e.2 ≤ u.2 := by
      rcases hB.sep e he w hw with rfl | h | h
      · exact hw2.le
      · exact h.trans ((hB.proper w hw).2.1.le.trans hw2.le)
      · linarith
    rwa [show e = u from Prod.ext hu1.symm (a2.antisymm a1)]
  exact (key hB hC h1 h2).antisymm (key hC hB h2 h1)

/-- There is at most one finest best partition. -/
theorem IsFinest.unique (hB : IsFinest f X B) (hC : IsFinest f X C) : B = C :=
  partition_eq hB.1.1 hC.1.1 (hB.2 C hC.1) (hC.2 B hB.1)

/-- An inner left edge is a right edge. -/
theorem left_is_right (hC : FreePartition C) {e : ℝ × ℝ} (he : e ∈ C) (h0 : 0 < e.1) :
    ∃ d ∈ C, d.2 = e.1 := by
  have he' := hC.proper e he
  obtain ⟨u, hu, hu0⟩ := hC.covers 0 ⟨le_rfl, zero_lt_one⟩
  have h1 : (C.filter fun d => d.2 ≤ e.1).Nonempty := by
    refine ⟨u, Finset.mem_filter.2 ⟨hu, ?_⟩⟩
    rcases hC.sep u hu e he with rfl | h | h
    · exact absurd hu0.1 (not_le.2 h0)
    · exact h
    · linarith [hu0.1]
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image _ (fun d : ℝ × ℝ => d.2) h1
  obtain ⟨hdC, hde⟩ := Finset.mem_filter.1 hd
  refine ⟨d, hdC, hde.antisymm (le_of_not_gt fun hlt => ?_)⟩
  have hd' := hC.proper d hdC
  obtain ⟨g, hg, hg1, hg2⟩ := hC.covers d.2 ⟨by linarith, by linarith⟩
  rcases hC.sep g hg e he with rfl | h | h
  · linarith
  · exact absurd (hmax g (Finset.mem_filter.2 ⟨hg, h⟩)) (not_le.2 hg2)
  · linarith

theorem cell_lt (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (i : Fin n) (m : ℕ) :
    X i < (m : ℝ) / n ↔ unitCell X i < m := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  rw [unitCell, Nat.floor_lt (mul_nonneg hn.le (hX i).1), lt_div_iff₀ hn, mul_comm]

theorem cell_mem (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) : unitCell X ∈ cells (Fin n) (Fintype.card (Fin n)) := by
  refine mem_cells.2 fun i => ?_
  have hn : (n : ℝ) ≠ 0 := by have := i.pos; positivity
  rw [Fintype.card_fin, ← cell_lt hX, div_self hn]; exact (hX i).2

/-- The bins that hold the blocks. -/
def blockBin (b : Fin n → Fin r) (i : Fin r) : ℝ × ℝ := ((cum b i : ℝ) / n, (cum b (i+1) : ℝ) / n)

def blockBins (b : Fin n → Fin r) : Bins := Finset.univ.image (blockBin b)

section
variable {b : Fin n → Fin r}

theorem mem_blockBins {d : ℝ × ℝ} : d ∈ blockBins b ↔ ∃ i, blockBin b i = d := by simp [blockBins]

theorem cum_lt {c : Fin n → ℕ} (hb : Blocks c b) (i : Fin r) : cum b i < cum b (i+1) := by
  rw [cum_succ]
  exact Nat.lt_add_of_pos_right (Fintype.card_pos_iff.2 ⟨⟨_, (hb.surj i).choose_spec⟩⟩)

theorem blockBins_free (hn : 0 < n) {c : Fin n → ℕ} (hb : Blocks c b) : FreePartition (blockBins b) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have top : cum b r = n := by rw [cum_top, Fintype.card_fin]
  refine ⟨?_, fun _ _ => ⟨trivial, trivial⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, rfl⟩ := mem_blockBins.1 hd
    have h1 : cum b (i+1) ≤ n := (cum_mono b i.2).trans top.le
    refine ⟨by unfold blockBin; positivity, div_lt_div_of_pos_right (by exact_mod_cast cum_lt hb i) hn', ?_⟩
    rw [blockBin, div_le_one hn']; exact_mod_cast h1
  · intro d hd e he
    obtain ⟨i, rfl⟩ := mem_blockBins.1 hd
    obtain ⟨j, rfl⟩ := mem_blockBins.1 he
    have hle {i j : Fin r} (h : i < j) : (blockBin b i).2 ≤ (blockBin b j).1 :=
      div_le_div_of_nonneg_right (by exact_mod_cast cum_mono b (show (i : ℕ) + 1 ≤ j from h)) hn'.le
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl (hle h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hle h))
  · intro t ht
    have h1 : ⌊(n : ℝ) * t⌋₊ < n := (Nat.floor_lt (mul_nonneg hn'.le ht.1)).2 (by nlinarith [ht.2])
    obtain ⟨i, j, h2, h3, h4⟩ := locate b (m := ⌊(n : ℝ) * t⌋₊ + 1) (by omega)
      (by rw [Fintype.card_fin]; omega)
    refine ⟨_, mem_blockBins.2 ⟨i, rfl⟩, ?_, ?_⟩
    · rw [blockBin, div_le_iff₀ hn', mul_comm]
      exact (Nat.cast_le.2 (by omega : cum b i ≤ ⌊(n : ℝ) * t⌋₊)).trans
        (Nat.floor_le (mul_nonneg hn'.le ht.1))
    · rw [blockBin, lt_div_iff₀ hn', mul_comm]
      refine (Nat.lt_floor_add_one _).trans_le ?_
      have := cum_succ b i
      exact_mod_cast (by omega : ⌊(n : ℝ) * t⌋₊ + 1 ≤ cum b (i+1))

/-- At its edges the empirical distribution function is on the diagonal. -/
theorem leftCDF_cum (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (hb : Blocks (unitCell X) b) {i : ℕ} (hi : i ≤ r) :
    leftCDF X ((cum b i : ℝ) / n) = (cum b i : ℝ) / n := by
  rw [leftCDF_grid hX]
  congr 2
  rw [below, cum]
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hb.lt x i hi)

theorem blockBins_loss (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (hb : Blocks (unitCell X) b) :
    histLoss flat X (blockBins b) = 0 := by
  have hf := blockBins_free hn hb
  rw [flat_loss hf]
  refine Finset.sum_eq_zero fun e he => ?_
  have hp := hf.proper e he
  have hm : sampleMass X e.1 e.2 = e.2 - e.1 := by
    obtain ⟨i, rfl⟩ := mem_blockBins.1 he
    rw [sampleMass_eq X hp.2.1.le, blockBin, leftCDF_cum hX hb i.2, leftCDF_cum hX hb i.2.le]
  rw [binLossOf_const (f := flat) (c := 1) hp.2.1 (fun _ _ => rfl), hm]
  simp

/-- **The blocks are the bins of the finest best partition.** -/
theorem blockBins_finest (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (hb : Blocks (unitCell X) b) :
    IsFinest flat X (blockBins b) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨blockBins_free hn hb, fun C _ => by
    rw [blockBins_loss hn hX hb]; exact histLoss_nonneg _ _ _⟩, fun C hC e he => ?_⟩
  have h0 : histLoss flat X C ≤ 0 := blockBins_loss hn hX hb ▸ hC.2 _ (blockBins_free hn hb)
  have right : ∀ e ∈ C, ∃ i : Fin r, (cum b (i+1) : ℝ) / n = e.2 := by
    intro e he
    have hp := hC.1.proper e he
    have h1 : leftCDF X e.2 = e.2 := by
      have := (knot_close (fun i => (hX i).1) hC.1 he).trans h0
      nlinarith [sq_nonneg (leftCDF X e.2 - e.2), pow_eq_zero_iff two_ne_zero |>.1
        (this.antisymm (sq_nonneg _))]
    have h2 := leftCDF_nat X e.2
    set N := (Finset.univ.filter fun i => X i < e.2).card
    have h3 : e.2 = (N : ℝ) / n := h1.symm.trans h2
    have h4 : N ∈ meetTimes (unitCell X) (Fintype.card (Fin n)) := by
      rw [Fintype.card_fin]
      refine mem_meetTimes.2 ⟨⟨?_, ?_⟩, ?_⟩
      · by_contra! h
        have : N = 0 := by omega
        rw [this] at h3; simp at h3; linarith
      · have := hp.2.2
        rw [h3, div_le_one hn'] at this; exact_mod_cast this
      · have h5 := leftCDF_grid hX N
        rw [← h3, h1, h3, div_left_inj₀ hn'.ne'] at h5; exact_mod_cast h5.symm
    rw [hb.meets] at h4
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h4
    exact ⟨i, by rw [h3, ← hi]⟩
  obtain ⟨i, hi⟩ := right e he
  refine ⟨?_, _, mem_blockBins.2 ⟨i, rfl⟩, hi⟩
  have hp := hC.1.proper e he
  rcases hp.1.eq_or_lt with h1 | h1
  · refine ⟨_, mem_blockBins.2 ⟨⟨0, i.pos⟩, rfl⟩, ?_⟩
    simp [blockBin, cum_zero, ← h1]
  · obtain ⟨d, hd, hde⟩ := left_is_right hC.1 he h1
    obtain ⟨j, hj⟩ := right d hd
    have hjr : (j : ℕ) + 1 < r := by
      refine lt_of_le_of_ne j.2 fun h => ?_
      rw [h, cum_top, Fintype.card_fin, div_self hn'.ne', hde] at hj
      linarith
    exact ⟨_, mem_blockBins.2 ⟨⟨j+1, hjr⟩, rfl⟩, hj.trans hde⟩

theorem blockBin_left (hn : 0 < n) {c : Fin n → ℕ} (hb : Blocks c b) :
    StrictMono fun i => (blockBin b i).1 := by
  intro i j hij
  have h1 := cum_lt hb i
  have h2 := cum_mono b (show (i : ℕ) + 1 ≤ j from hij)
  exact div_lt_div_of_pos_right (by exact_mod_cast h1.trans_le h2) (by exact_mod_cast hn)

theorem blockBins_contents (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (hb : Blocks (unitCell X) b) :
    HasContents X (blockBins b) (sizes b) := by
  refine ⟨blockBin b, blockBin_left hn hb, fun d => mem_blockBins, fun i => ?_⟩
  rw [sizes, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  rw [blockBin, mem_Ico, ← not_lt, cell_lt hX, cell_lt hX, hb.lt x _ i.2.le, hb.lt x _ i.2, Fin.ext_iff]
  omega
end

/-- The contents from left to right are determined. -/
theorem HasContents.unique {k l : Fin r → ℕ} (hk : HasContents X B k) (hl : HasContents X B l) :
    k = l := by
  obtain ⟨e, h1, h2, h3⟩ := hk
  obtain ⟨d, h4, h5, h6⟩ := hl
  have he : range e = range d := by ext x; exact (h2 x).symm.trans (h5 x)
  have h7 : (fun i => (e i).1) = fun i => (d i).1 := by
    refine (h1.range_inj_of_wellFoundedLT h4).1 ?_
    rw [show (fun i => (e i).1) = Prod.fst ∘ e from rfl, show (fun i => (d i).1) = Prod.fst ∘ d from rfl,
      range_comp, range_comp, he]
  have h8 : e = d := by
    funext i
    obtain ⟨j, hj⟩ : e i ∈ range d := he ▸ mem_range_self i
    have : j = i := h4.injective ((congrArg Prod.fst hj).trans (congrFun h7 i))
    rw [← hj, this]
  funext i
  rw [← h3, ← h6, h8]

theorem HasContents.card {k : Fin r → ℕ} (hk : HasContents X B k) : B.card = r := by
  obtain ⟨e, h1, h2, _⟩ := hk
  have h3 : B = Finset.univ.image e := by ext d; rw [h2]; simp
  rw [h3, Finset.card_image_of_injective _ fun i j h => h1.injective (congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

/-- **There is exactly one finest best partition**, for every sample in [0,1). -/
theorem exists_finest (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) : ∃! B, IsFinest flat X B := by
  obtain ⟨b, hb⟩ := exists_blocks (cell_mem hX) rfl
  exact ⟨_, blockBins_finest hn hX hb, fun C hC => hC.unique (blockBins_finest hn hX hb)⟩

/-- The contents of its bins are the sizes of the blocks of cells. -/
theorem finest_contents_iff (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (k : Fin r → ℕ) :
    (∃ B, IsFinest flat X B ∧ HasContents X B k) ↔
      ∃ b : Fin n → Fin r, Blocks (unitCell X) b ∧ sizes b = k := by
  constructor
  · rintro ⟨B, hB, hk⟩
    obtain ⟨b, hb⟩ := exists_blocks (cell_mem hX) rfl
    have h1 := hB.unique (blockBins_finest hn hX hb)
    subst h1
    have h2 := blockBins_contents hn hX hb
    have h3 := hk.card.symm.trans h2.card
    subst h3
    exact ⟨b, hb, h2.unique hk⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, blockBins_finest hn hX hb, blockBins_contents hn hX hb⟩

/-- Its number of bins is the number of meetings. -/
theorem finest_card (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (hB : IsFinest flat X B) :
    B.card = (meetTimes (unitCell X) n).card := by
  obtain ⟨b, hb⟩ := exists_blocks (cell_mem hX) rfl
  rw [hB.unique (blockBins_finest hn hX hb), (blockBins_contents hn hX hb).card, Fintype.card_fin]

end OracleCount
