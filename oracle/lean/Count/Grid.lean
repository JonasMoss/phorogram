module

public import Count.Sample

/-!
# Finite grid minimizers and single-bin comparisons

Represent a partition by its finite set of pairs of consecutive endpoints.
The admissible knot predicate can be a grid or the entire real line.
Only the grid existence theorem uses finiteness of the set of partitions.
All masses use [l,r), as appropriate when the sample lies in (0,1).
-/

@[expose] public section
namespace OracleCount
noncomputable section

abbrev Bins := Finset (ℝ × ℝ)

structure PartitionOn (allowed : ℝ → Prop) (B : Bins) : Prop where
  proper : ∀ e ∈ B, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1
  knots : ∀ e ∈ B, allowed e.1 ∧ allowed e.2
  sep : ∀ e ∈ B, ∀ f ∈ B, e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1
  covers : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∃ e ∈ B, t ∈ Set.Ico e.1 e.2

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {l x r ε : ℝ}

def totalLoss (X : Fin n → ℝ) (B : Bins) : ℝ := ∑ e ∈ B, sampleLoss X e.1 e.2

def occupied (X : Fin n → ℝ) (B : Bins) : ℕ :=
  (B.filter fun e => 0 < sampleMass X e.1 e.2).card

/-- Compare with every admissible partition, including ties. -/
structure NearFit (X : Fin n → ℝ) (allowed : ℝ → Prop) (B : Bins) (ε : ℝ) : Prop where
  valid : PartitionOn allowed B
  bound : ∀ C, PartitionOn allowed C → totalLoss X B ≤ totalLoss X C + ε

abbrev GridMinimizer (X : Fin n → ℝ) (G : ℕ) (B : Bins) :=
  NearFit X (OnGrid G) B 0

def splitBin (B : Bins) (l x r : ℝ) : Bins :=
  insert (l,x) (insert (x,r) (B.erase (l,r)))

theorem PartitionOn.split (h : PartitionOn allowed B) (he : (l,r) ∈ B)
    (hlx : l < x) (hxr : x < r) (hx : allowed x) :
    PartitionOn allowed (splitBin B l x r) := by
  obtain ⟨hl, _, hr⟩ := h.proper _ he
  obtain ⟨hal, har⟩ := h.knots _ he
  have old (e : ℝ × ℝ) (he' : e ∈ B.erase (l,r)) : e.2 ≤ l ∨ r ≤ e.1 := by
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp he'
    exact (h.sep _ hb _ he).resolve_left hne
  unfold splitBin
  constructor
  · intro e he'
    simp only [Finset.mem_insert] at he'
    rcases he' with rfl | rfl | hm
    · exact ⟨hl, hlx, hxr.le.trans hr⟩
    · exact ⟨hl.trans hlx.le, hxr, hr⟩
    · exact h.proper _ (Finset.mem_erase.mp hm).2
  · intro e he'
    simp only [Finset.mem_insert] at he'
    rcases he' with rfl | rfl | hm
    · exact ⟨hal, hx⟩
    · exact ⟨hx, har⟩
    · exact h.knots _ (Finset.mem_erase.mp hm).2
  · intro e he' f hf'
    simp only [Finset.mem_insert] at he' hf'
    rcases he' with rfl | rfl | hm <;> rcases hf' with rfl | rfl | hn
    · exact Or.inl rfl
    · exact Or.inr (Or.inl le_rfl)
    · exact Or.inr ((old _ hn).symm.imp_left (hxr.le.trans ·))
    · exact Or.inr (Or.inr le_rfl)
    · exact Or.inl rfl
    · exact Or.inr ((old _ hn).symm.imp_right (·.trans hlx.le))
    · exact Or.inr ((old _ hm).imp_right (hxr.le.trans ·))
    · exact Or.inr ((old _ hm).imp_left (·.trans hlx.le))
    · exact h.sep _ (Finset.mem_erase.mp hm).2 _ (Finset.mem_erase.mp hn).2
  · intro t ht
    obtain ⟨e, he', ht'⟩ := h.covers _ ht
    by_cases heq : e = (l,r)
    · subst e
      rcases lt_or_ge t x with htx | htx
      · exact ⟨(l,x), by simp, ht'.1, htx⟩
      · exact ⟨(x,r), by simp, htx, ht'.2⟩
    · exact ⟨e, by simp [heq, he'], ht'⟩

theorem PartitionOn.split_loss (h : PartitionOn allowed B) (he : (l,r) ∈ B)
    (hlx : l < x) (hxr : x < r) (X : Fin n → ℝ) :
    totalLoss X B - totalLoss X (splitBin B l x r) = sampleGain X l x r := by
  have h₁ : (l,x) ∉ B := by
    intro hm
    have hsep := h.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have h₂ : (x,r) ∉ B := by
    intro hm
    have hsep := h.sep _ hm _ he
    simp only [Prod.mk.injEq] at hsep
    grind
  have hn : (l,x) ∉ insert (x,r) (B.erase (l,r)) := by simp [h₁, hlx.ne]
  have hm : (x,r) ∉ B.erase (l,r) := by simp [h₂]
  unfold totalLoss splitBin sampleGain
  rw [← Finset.add_sum_erase B _ he, Finset.sum_insert hn, Finset.sum_insert hm]
  ring

/-- A near-minimizer on any knot set containing the grid passes every grid
split test. This includes comparisons with all unrestricted partitions. -/
theorem NearFit.gridSplitBound (h : NearFit X allowed B ε)
    (hall : ∀ t, OnGrid G t → allowed t) (he : (l,r) ∈ B) : GridSplitBound X G l r ε := by
  intro x hx hlx hxr
  rw [← h.valid.split_loss he hlx hxr X]
  linarith [h.bound _ (h.valid.split he hlx hxr (hall _ hx))]

theorem NearFit.separate (h : NearFit X allowed B ε)
    (hall : ∀ t, OnGrid G t → allowed t) (he : (l,r) ∈ B)
    {β κ : ℝ} (hn : 0 < n) (hG : 0 < G) (hβ : 0 < β) (hκ : 0 < κ)
    (hsize : 2 * κ ≤ β ^ 2 / 72) (hsmall : 4 * (κ / n ^ 2) ≤ β / n)
    (hmesh : 3 / (G : ℝ) ≤ κ / n ^ 2) (hε : ε < β * κ / (6 * n ^ 3))
    (hloss : (n : ℝ) * sampleLoss X l r ≤ 3 / 4) :
    Set.Subsingleton {x | x ∈ Set.Icc l r ∧ RobustCrossing X l r (β / n) x} := by
  obtain ⟨hl, hlr, hr⟩ := h.valid.proper _ he
  exact (h.gridSplitBound hall he).separate hn hG hβ hκ hsize hsmall hmesh hε
    hl hr (sampleHeight_le hn hlr hr hloss)

theorem RobustCrossing.occupied_bin {m : ℝ} (h : RobustCrossing X l r m x)
    (hm : 0 < m) (hlr : l < r) (hlx : l ≤ x) : 0 < sampleMass X l r := by
  by_contra! hp
  have ht := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlx)
    (div_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr hlr.le))
  have hf := h.1
  unfold fittedCDF sampleHeight at hf
  linarith [leftCDF_mono X hlx]

/-- Count crossings in low-loss bins. The set of locations and its witnessing
bins can depend on the sample and on the chosen near-minimizer. -/
theorem NearFit.crossings_le_occupied (h : NearFit X allowed B ε)
    (hall : ∀ t, OnGrid G t → allowed t)
    {β κ : ℝ} (hn : 0 < n) (hG : 0 < G) (hβ : 0 < β) (hκ : 0 < κ)
    (hsize : 2 * κ ≤ β ^ 2 / 72) (hsmall : 4 * (κ / n ^ 2) ≤ β / n)
    (hmesh : 3 / (G : ℝ) ≤ κ / n ^ 2) (hε : ε < β * κ / (6 * n ^ 3))
    (S : Finset ℝ) (hs : ∀ t ∈ S, ∃ e ∈ B, t ∈ Set.Icc e.1 e.2 ∧
      RobustCrossing X e.1 e.2 (β / n) t ∧ (n : ℝ) * sampleLoss X e.1 e.2 ≤ 3 / 4) :
    S.card ≤ occupied X B := by
  classical
  choose! f hf using hs
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    obtain ⟨he, hmem, hc, _⟩ := hf t ht
    exact Finset.mem_filter.mpr ⟨he, hc.occupied_bin (by positivity)
      (h.valid.proper _ he).2.1 hmem.1⟩
  · intro s hs t ht hst
    obtain ⟨he, hmem, hc, hloss⟩ := hf s hs
    have hother := hf t ht
    rw [← hst] at hother
    exact h.separate hall he hn hG hβ hκ hsize hsmall hmesh hε hloss
      ⟨hmem, hc⟩ ⟨hother.2.1, hother.2.2.1⟩

theorem unit_partition (hG : 0 < G) : PartitionOn (OnGrid G) {(0,1)} := by
  have h₀ : OnGrid G 0 := ⟨0, Nat.zero_le _, by simp⟩
  have h₁ : OnGrid G 1 := ⟨G, le_rfl, (div_self (by positivity : (G : ℝ) ≠ 0)).symm⟩
  constructor <;> simp [h₀, h₁]

/-- An enumeration for existence proofs. The grid only constrains endpoints. -/
def gridPartitions (G : ℕ) : Finset Bins := by
  classical
  let pts := (Finset.range (G + 1)).image fun i : ℕ => (i : ℝ) / G
  exact (pts ×ˢ pts).powerset.filter (PartitionOn (OnGrid G))

theorem mem_gridPartitions : B ∈ gridPartitions G ↔ PartitionOn (OnGrid G) B := by
  classical
  unfold gridPartitions
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro e he
  obtain ⟨⟨i, hi, h₁⟩, j, hj, h₂⟩ := h.knots _ he
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range_succ_iff.mpr hi, h₁.symm⟩,
     Finset.mem_image.mpr ⟨j, Finset.mem_range_succ_iff.mpr hj, h₂.symm⟩⟩

theorem gridMinimizer_exists (X : Fin n → ℝ) (hG : 0 < G) :
    ∃ B, GridMinimizer X G B := by
  obtain ⟨B, hb, hmin⟩ := Finset.exists_min_image (gridPartitions G) (totalLoss X)
    ⟨_, mem_gridPartitions.mpr (unit_partition hG)⟩
  refine ⟨B, mem_gridPartitions.mp hb, fun C hc => ?_⟩
  simpa using hmin C (mem_gridPartitions.mpr hc)

/-- The smallest and largest *occupied* counts among all exact minimizers
are attained. No uniqueness assumption or deterministic tie-breaking. -/
theorem grid_extrema (X : Fin n → ℝ) (hG : 0 < G) :
    ∃ Bmin Bmax, GridMinimizer X G Bmin ∧ GridMinimizer X G Bmax ∧
      ∀ B, GridMinimizer X G B →
        occupied X Bmin ≤ occupied X B ∧ occupied X B ≤ occupied X Bmax := by
  classical
  let S := (gridPartitions G).filter (GridMinimizer X G)
  have hs (B : Bins) : B ∈ S ↔ GridMinimizer X G B :=
    Finset.mem_filter.trans ⟨And.right, fun h => ⟨mem_gridPartitions.mpr h.valid, h⟩⟩
  obtain ⟨B, hb⟩ := gridMinimizer_exists X hG
  have hne : S.Nonempty := ⟨_, (hs _).mpr hb⟩
  obtain ⟨Bmin, hmin, h₁⟩ := Finset.exists_min_image S (occupied X) hne
  obtain ⟨Bmax, hmax, h₂⟩ := Finset.exists_max_image S (occupied X) hne
  exact ⟨_, _, (hs _).mp hmin, (hs _).mp hmax, fun C hc =>
    ⟨h₁ C ((hs _).mpr hc), h₂ C ((hs _).mpr hc)⟩⟩

end
end OracleCount
