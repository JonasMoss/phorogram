module

public import GridH1.Merge

/-! # A minimizer with the least count and few empty bins

Two adjacent empty bins can be merged without a change of the loss. Hence some minimizer with the
least number of occupied bins has no two adjacent empty bins, and then at most 2 k + 1 bins if k of
them are occupied. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f : ℝ → ℝ} {n G m : ℕ} {B : Bins} {k : ℕ → ℕ}

theorem mass_nonneg (X : Fin n → ℝ) (l r : ℝ) : 0 ≤ sampleMass X l r := by
  unfold sampleMass; positivity

/-- Merging two empty bins does not change the loss. -/
theorem empty_join (hf : Continuous f) (X : Fin n → ℝ) {l x r : ℝ} (hlx : l < x) (hxr : x < r)
    (h1 : sampleMass X l x = 0) (h2 : sampleMass X x r = 0) :
    binLossOf f X l r - binLossOf f X l x - binLossOf f X x r = 0 := by
  have h3 := sampleMass_split X hlx.le hxr.le
  rw [h1, h2, add_zero] at h3
  have h4 := sampleMass_eq X hlx.le
  have h5 : fittedCDF X l r x - leftCDF X x = 0 := by
    unfold fittedCDF sampleHeight
    rw [← h3]; rw [h1] at h4; rw [zero_div, mul_zero, add_zero]; linarith
  rw [bin_gain hf hlx hxr, h5]
  simp

theorem min_no_empty (hf : Continuous f) (X : Fin n → ℝ) (hG : 0 < G) :
    ∃ B, GridFit f X G B ∧ gridMinOf f G X = (occupied X B:ℝ) ∧
      ∀ l x r, (l,x) ∈ B → (x,r) ∈ B → 0 < sampleMass X l x ∨ 0 < sampleMass X x r := by
  let S := (gridPartitions G).filter fun B => GridFit f X G B ∧
    gridMinOf f G X = (occupied X B:ℝ)
  have hS : S.Nonempty := by
    obtain ⟨C, _, hC, _, he, _⟩ := counts_attained f X hG
    exact ⟨C, Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr hC.1, hC, he⟩⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image S Finset.card hS
  obtain ⟨_, hB, hocc⟩ := Finset.mem_filter.mp hB
  refine ⟨B, hB, hocc, fun l x r he hx => ?_⟩
  by_contra! h0
  have hloss := join_lossOf hB.1 he hx f X
  rw [empty_join hf X (hB.1.proper _ he).2.1 (hB.1.proper _ hx).2.1
    (le_antisymm h0.1 (mass_nonneg X _ _)) (le_antisymm h0.2 (mass_nonneg X _ _))] at hloss
  have hJv := hB.1.join he hx
  have hJ : GridFit f X G (joinBin B l x r) := ⟨hJv, fun C hC => by
    rw [hJv.histLoss_cont X hf, hC.histLoss_cont X hf]
    linarith [gridFit_lossOf hf hB hC]⟩
  have hle := hB.1.join_occupied he hx X
  have hge := (gridFit_between hJ).1
  rw [hocc] at hge
  have hge' : occupied X B ≤ occupied X (joinBin B l x r) := by exact_mod_cast hge
  have := hmin _ (Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr hJ.1, hJ, by
    rw [hocc]; exact_mod_cast le_antisymm hge' hle⟩)
  have hcard := hB.1.join_card he hx
  omega

/-- At least one bin of each pair is occupied. -/
theorem seq_le_twice (s : GridSeq B G m k) (hG : 0 < G) (X : Fin n → ℝ)
    (h : ∀ l x r, (l,x) ∈ B → (x,r) ∈ B → 0 < sampleMass X l x ∨ 0 < sampleMass X x r) :
    m ≤ 2*occupied X B + 1 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 (j : ℕ) : ∃ i, (i = 2*j ∨ i = 2*j+1) ∧
      (j < m/2 → 0 < sampleMass X ((k i:ℝ)/G) ((k (i+1):ℝ)/G)) := by
    by_cases hj : j < m/2
    · rcases h _ _ _ (s.mem (2*j) (by omega)) (s.mem (2*j+1) (by omega)) with h' | h'
      · exact ⟨2*j, .inl rfl, fun _ => h'⟩
      · exact ⟨2*j+1, .inr rfl, fun _ => h'⟩
    · exact ⟨2*j, .inl rfl, fun h' => (hj h').elim⟩
  choose i hi hocc using h1
  have key : m/2 ≤ occupied X B := by
    rw [← Finset.card_range (m/2)]
    refine Finset.card_le_card_of_injOn (fun j => ((k (i j):ℝ)/G, (k (i j+1):ℝ)/G)) ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨s.mem _ (by have := hi j; omega), hocc j hj'⟩)
    · intro j hj j' hj' he
      have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      have h3 := Finset.mem_range.mp (Finset.mem_coe.mp hj')
      have h4 : k (i j) = k (i j') := by
        have := (div_left_inj₀ hG'.ne').mp (congrArg Prod.fst he)
        exact_mod_cast this
      have h5 := hi j
      have h6 := hi j'
      by_contra hne
      rcases lt_or_gt_of_ne hne with h7 | h7
      · have := s.lt_of_lt (show i j < i j' by omega) (by omega); omega
      · have := s.lt_of_lt (show i j' < i j by omega) (by omega); omega
  omega

theorem seq_card (s : GridSeq B G m k) : B.card ≤ m := by
  have hsub : B ⊆ (Finset.range m).image fun i => ((k i:ℝ)/G, (k (i+1):ℝ)/G) := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := s.all e he
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range m).le)

end OracleCount.GridH1
