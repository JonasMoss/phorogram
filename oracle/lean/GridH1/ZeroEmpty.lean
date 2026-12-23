module

public import GridH1.Merge
public import GridH1.ZeroFull
public import GridH1.Counts

/-! # A minimizer with the largest count and without two adjacent empty bins

Two adjacent empty bins can be joined. The loss and the number of occupied bins stay the same. So
among the minimizers with the largest count, the one with the fewest bins has no such pair. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {l x r : ℝ}

theorem zero_empty_loss (h : sampleMass X l r = 0) : binLossOf f X l r = ∫ z in l..r, f z ^ 2 := by
  simp [binLossOf, sampleHeight, h]

theorem zero_empty_join (hf : Continuous f) (h : GridFit f X G B) (he : (l,x) ∈ B) (hr : (x,r) ∈ B)
    (h0 : sampleMass X l x = 0) (h1 : sampleMass X x r = 0) :
    GridFit f X G (joinBin B l x r) ∧ occupied X B ≤ occupied X (joinBin B l x r) := by
  have hlx : l < x := (h.1.proper _ he).2.1
  have hxr : x < r := (h.1.proper _ hr).2.1
  have hj := h.1.join he hr
  have h2 : sampleMass X l r = 0 := by
    rw [← sampleMass_split X hlx.le hxr.le, h0, h1, add_zero]
  have h3 := join_lossOf h.1 he hr f X
  have hI (a b : ℝ) : IntervalIntegrable (fun z => f z ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable _ _
  rw [zero_empty_loss h0, zero_empty_loss h1, zero_empty_loss h2,
    ← intervalIntegral.integral_add_adjacent_intervals (hI l x) (hI x r)] at h3
  refine ⟨⟨hj, fun C hC => ?_⟩, Finset.card_le_card fun e hm => ?_⟩
  · have h4 := gridFit_lossOf hf h hC
    rw [← hC.histLoss_cont X hf] at h4
    have h5 := hj.histLoss_cont X hf
    change histLoss f X _ = _ at h5
    rw [h5]
    linarith
  · obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_,
      Finset.mem_erase.mpr ⟨?_, hm⟩⟩), hp⟩
    · rintro rfl; rw [h1] at hp; exact lt_irrefl _ hp
    · rintro rfl; rw [h0] at hp; exact lt_irrefl _ hp

theorem full_minimizer (hf : Continuous f) (X : Fin n → ℝ) (hn : 0 < n) (hG : 0 < G) :
    ∃ B, GridFit f X G B ∧ gridMaxOf f G X = occupied X B ∧
      ∀ m k, GridSeq B G m k → Full X G m k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨_, C, _, hC, _, hm⟩ := counts_attained f X hG
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image ((gridPartitions G).filter fun B =>
    GridFit f X G B ∧ gridMaxOf f G X = occupied X B) Finset.card
    ⟨C, Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr hC.1, hC, hm⟩⟩
  obtain ⟨-, hB1, hB2⟩ := Finset.mem_filter.mp hB
  refine ⟨B, hB1, hB2, fun m k s i hi => ?_⟩
  by_contra hno
  push Not at hno
  have m1 := s.mem i (by omega)
  have m2 : ((k (i+1):ℝ)/G, (k (i+2):ℝ)/G) ∈ B := s.mem (i+1) (by omega)
  have p1 := (hB1.1.proper _ m1).2.1
  have p2 := (hB1.1.proper _ m2).2.1
  simp only at p1 p2
  have zero {l r : ℝ} (h : ∀ p, l ≤ X p → r ≤ X p) : sampleMass X l r = 0 := by
    unfold sampleMass
    rw [Finset.sum_eq_zero fun p _ => ite_eq_right fun h' => (h p h'.1).not_gt h'.2, zero_div]
  have z1 := zero (l := (k i:ℝ)/G) (r := (k (i+1):ℝ)/G) fun p hp => p2.le.trans (hno p hp)
  have z2 := zero (l := (k (i+1):ℝ)/G) (r := (k (i+2):ℝ)/G) fun p hp => hno p (p1.le.trans hp)
  obtain ⟨h1, h2⟩ := zero_empty_join hf hB1 m1 m2 z1 z2
  have h3 : gridMaxOf f G X = occupied X (joinBin B ((k i:ℝ)/G) ((k (i+1):ℝ)/G)
      ((k (i+2):ℝ)/G)) := by
    refine le_antisymm ?_ (gridFit_between h1).2
    rw [hB2]; exact_mod_cast h2
  have h4 := hmin _ (Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr h1.1, h1, h3⟩)
  have h5 := hB1.1.join_card m1 m2
  omega

end OracleCount.GridH1
